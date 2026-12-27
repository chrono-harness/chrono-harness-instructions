#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn release_version_line() -> (value: &'static str)
    ensures value@ == "chrono-instructions 0.1.29\n"@,
{ "chrono-instructions 0.1.29\n" }
}

#[cfg(not(verus_keep_ghost))]
use chrono_instructions::{dispatch, generate, init, test_support};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::ffi::OsString;
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
#[path = "../../instructions/src/main.rs"]
#[allow(dead_code)]
mod cli;
#[cfg(not(verus_keep_ghost))]
use cli::log as command_log;
#[cfg(not(verus_keep_ghost))]
use tempfile::TempDir;

#[cfg(not(verus_keep_ghost))]
const METHOD: &str = ".chrono-harness/instructions/methodology.md";
#[cfg(not(verus_keep_ghost))]
const CONTEXT: &str = ".chrono-harness/instructions/host-context.md";
#[cfg(not(verus_keep_ghost))]
const MANIFEST: &str = ".chrono-harness/instructions/manifest.json";
#[cfg(not(verus_keep_ghost))]
const BEGIN: &str = "<!-- chrono-instructions:begin -->";
#[cfg(not(verus_keep_ghost))]
const END: &str = "<!-- chrono-instructions:end -->";

#[cfg(unix)]
#[test]
fn literal_core_and_relative_alias_are_the_default_layout() {
    let host = Host::new();
    let method = "\u{feff}方法\r\nwithout final newline".as_bytes();
    fs::write(&host.method, method).unwrap();
    host.init().unwrap();
    assert!(
        fs::symlink_metadata(host.root.join("AGENTS.md"))
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(
        fs::read_link(host.root.join("AGENTS.md"))
            .unwrap()
            .as_os_str(),
        "CLAUDE.md"
    );
    let guide = host.read("CLAUDE.md");
    assert!(guide.windows(method.len()).any(|part| part == method));
    assert_eq!(host.read("AGENTS.md"), guide);
}

#[test]
fn registered_guide_and_catalog_failures_preserve_the_entire_host() {
    use serde_json::{Value, json};
    const CATALOG: &str = ".chrono-harness/instructions/catalog.json";
    let host = Host::new();
    host.init().unwrap();
    let mut manifest: Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    let root = manifest["outputs"][0].clone();
    let id = root["id"].as_str().unwrap();
    let catalog: Value = serde_json::from_slice(&host.read(CATALOG)).unwrap();
    let check = |input: &str, bad: &Value, message: &str| {
        host.write(input, serde_json::to_vec(bad).unwrap());
        let before = host.snapshot();
        let error = generate(&host.root).unwrap_err();
        assert!(error.ends_with(message), "{error} != {message}");
        assert_eq!(host.snapshot(), before);
    };
    manifest["outputs"] = json!([root, root]);
    check(MANIFEST, &manifest, &format!("duplicate output ID {id}"));
    manifest["outputs"][1]["id"] = json!("second");
    check(MANIFEST, &manifest, "duplicate output path CLAUDE.md");
    manifest["outputs"] = json!([]);
    check(
        MANIFEST,
        &manifest,
        "registration must contain exactly one root-guide",
    );
    manifest["outputs"] = json!([root]);
    manifest["outputs"][0]["path"] = json!("other.md");
    check(MANIFEST, &manifest, "root-guide path must be CLAUDE.md");
    manifest["outputs"][0]["path"] = json!("CLAUDE.md");
    manifest["outputs"][0]["title"] = json!("Local policy");
    host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
    generate(&host.root).unwrap();
    assert!(
        String::from_utf8(host.read("AGENTS.md"))
            .unwrap()
            .contains("# Local policy")
    );
    assert_eq!(host.read("AGENTS.md"), host.read("CLAUDE.md"));
    let mut bad = catalog.clone();
    let repeated = catalog["locales"][0].clone();
    bad["locales"]
        .as_array_mut()
        .unwrap()
        .push(repeated.clone());
    check(
        CATALOG,
        &bad,
        &format!("duplicate locale {}", repeated["id"].as_str().unwrap()),
    );
    bad = catalog.clone();
    let atom = catalog["atoms"][0].clone();
    bad["atoms"].as_array_mut().unwrap().push(atom.clone());
    check(
        CATALOG,
        &bad,
        &format!("duplicate atom {}", atom["id"].as_str().unwrap()),
    );
    let mut bad = catalog;
    let variant = bad["atoms"][0]["variants"][0].clone();
    bad["atoms"][0]["variants"]
        .as_array_mut()
        .unwrap()
        .push(variant.clone());
    check(
        CATALOG,
        &bad,
        &format!(
            "atom {}: duplicate variant {}",
            atom["id"].as_str().unwrap(),
            variant["locale"].as_str().unwrap()
        ),
    );
}

#[test]
fn path_claims_preserve_sources_and_report_the_first_registered_conflict() {
    use serde_json::{Value, json};
    const CATALOG: &str = ".chrono-harness/instructions/catalog.json";
    let host = Host::new();
    host.write("CLAUDE.md", "Repository-specific instructions.\n");
    host.init().unwrap();
    let mut catalog: Value = serde_json::from_slice(&host.read(CATALOG)).unwrap();
    let mut manifest: Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    let mut shared = catalog["atoms"][0].clone();
    shared["id"] = json!("shared.method");
    catalog["atoms"].as_array_mut().unwrap().push(shared);
    manifest["outputs"][0]["roots"] = json!(["legacy.method", "shared.method"]);
    let mut register = |paths: &[&str]| {
        let mut outputs = vec![manifest["outputs"][0].clone()];
        for (i, path) in paths.iter().enumerate() {
            outputs.push(
                json!({"id": format!("guide{i}"), "path": path, "format": "markdown",
                                "locale": "und", "roots": ["legacy.method"]}),
            );
        }
        manifest["outputs"] = json!(outputs);
        host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
    };
    host.write(CATALOG, serde_json::to_vec(&catalog).unwrap());
    // A path sharing the first few bytes need not belong to the same directory.
    register(&["guide/a", "guide-note", "guide/b"]);
    generate(&host.root).unwrap();
    assert!(
        host.read("CLAUDE.md")
            .starts_with(b"Repository-specific instructions.")
    );
    assert_alias(&host);

    let rejected = |reason: &str| {
        let before = host.snapshot();
        let error = generate(&host.root).unwrap_err();
        assert_eq!(error, reason);
        assert_eq!(host.snapshot(), before);
    };
    register(&[
        "z-dir/file",
        "z-dir",
        "a-dir/second",
        "a-dir",
        "a-dir-note",
        "a-dir/first",
    ]);
    rejected("file/ancestor conflict: a-dir and a-dir/first");

    register(&[CONTEXT, "z-dir/child", "z-dir"]);
    rejected(&format!("{CONTEXT}: source/output/alias overlap"));
    catalog["atoms"][0]["variants"][0]["source"]["path"] = json!(CONTEXT);
    host.write(CATALOG, serde_json::to_vec(&catalog).unwrap());
    rejected(&format!("{CONTEXT}: source/control overlap"));
}

#[cfg(not(verus_keep_ghost))]
fn assert_alias(host: &Host) {
    let path = host.root.join("AGENTS.md");
    assert!(
        fs::symlink_metadata(&path)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert_eq!(fs::read_link(path).unwrap().as_os_str(), "CLAUDE.md");
    assert!(
        fs::symlink_metadata(host.root.join("CLAUDE.md"))
            .unwrap()
            .file_type()
            .is_file()
    );
    assert_eq!(host.read("AGENTS.md"), host.read("CLAUDE.md"));
}

#[cfg(not(verus_keep_ghost))]
fn expected_root(body: &[u8], locale: &str, title: Option<&str>) -> Vec<u8> {
    let asset: serde_json::Value = serde_json::from_slice(
        &fs::read(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../assets/instructions/catalog.json"),
        )
        .unwrap(),
    )
    .unwrap();
    let frame = asset["locales"]
        .as_array()
        .unwrap()
        .iter()
        .find(|l| l["id"] == locale)
        .unwrap()["root_frame"]
        .as_str()
        .unwrap();
    let heading = title.map(|t| format!("# {t}\n\n")).unwrap_or_default();
    [BEGIN.as_bytes(), format!("\n{frame}\n\nmanifest: `{MANIFEST}`\ncatalog: `.chrono-harness/instructions/catalog.json`\nhost_context: `{CONTEXT}`\n\n{heading}").as_bytes(), body, b"\n", END.as_bytes(), b"\n"].concat()
}
#[cfg(not(verus_keep_ghost))]
fn expected_guide(method: &[u8]) -> Vec<u8> {
    expected_root(method, "und", None)
}
#[cfg(not(verus_keep_ghost))]
fn fresh_default_guide() -> Vec<u8> {
    // Donor/context tests compare with a pristine consumer, independently of
    // presentation order. Layout behavior has its own synthetic contract tests.
    let host = Host::new();
    assert_eq!(cli_init(&host, None, None).exit_code, 0);
    host.read("CLAUDE.md")
}

#[cfg(not(verus_keep_ghost))]
fn cli_init(
    host: &Host,
    method: Option<&Path>,
    context: Option<&Path>,
) -> chrono_instructions::CliOutput {
    let mut args = vec![
        "init".into(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
    ];
    for (flag, path) in [("--methodology", method), ("--host-context", context)] {
        if let Some(path) = path {
            args.extend([flag.into(), path.as_os_str().to_owned()]);
        }
    }
    dispatch(&args)
}

#[test]
fn generate_uses_registered_path_components_and_preserves_rejected_hosts() {
    let host = Host::new();
    host.init().unwrap();
    let mut manifest: serde_json::Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    let mut output = manifest["outputs"][0].clone();
    output["id"] = "notes".into();
    output["format"] = "markdown".into();
    output["title"] = "Notes".into();
    manifest["outputs"].as_array_mut().unwrap().push(output);
    let last = manifest["outputs"].as_array().unwrap().len() - 1;
    for path in ["docs/项目/说明.md", ".chrono-harness/state-notes/guide.md"] {
        manifest["outputs"][last]["path"] = path.into();
        host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
        generate(&host.root).unwrap();
        assert!(!host.read(path).is_empty());
    }
    for (path, diagnostic) in [
        ("/docs/notes.md", "expected canonical relative path"),
        ("docs/../notes.md", "expected canonical relative path"),
        ("docs/notes.md/", "expected canonical relative path"),
        ("docs/na\\me.md", "expected canonical relative path"),
        ("docs/na\u{85}me.md", "expected canonical relative path"),
        ("docs//notes.md", "expected canonical relative path"),
        ("docs/./notes.md", "expected canonical relative path"),
        (
            ".chrono-harness/state/notes.md",
            "reserved instruction state or policy path",
        ),
        (
            ".chrono-harness/retention.json",
            "reserved instruction state or policy path",
        ),
    ] {
        manifest["outputs"][last]["path"] = path.into();
        host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
        let before = host.snapshot();
        assert!(generate(&host.root).unwrap_err().ends_with(diagnostic));
        assert_eq!(host.snapshot(), before);
    }
    manifest["outputs"][last]["path"] = "docs/notes.md".into();
    manifest["host_context"] = "docs/context.md".into();
    host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
    let before = host.snapshot();
    assert!(
        generate(&host.root)
            .unwrap_err()
            .ends_with("registered inputs must be under .chrono-harness/")
    );
    assert_eq!(host.snapshot(), before);
}

#[cfg(not(verus_keep_ghost))]
struct Host {
    temp: TempDir,
    root: PathBuf,
    method: PathBuf,
    context: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
impl Host {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("host with spaces");
        fs::create_dir(&root).unwrap();
        let method = temp.path().join("selected method.md");
        let context = temp.path().join("selected context.md");
        fs::write(&method, "方法：核对证据。\r\n").unwrap();
        fs::write(&context, b"").unwrap();
        Self {
            temp,
            root,
            method,
            context,
        }
    }

    fn init(&self) -> Result<Vec<PathBuf>, String> {
        init(&self.root, &self.method, &self.context)
    }

    fn write(&self, relative: &str, bytes: impl AsRef<[u8]>) {
        let path = self.root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    fn read(&self, relative: &str) -> Vec<u8> {
        fs::read(self.root.join(relative)).unwrap()
    }

    fn snapshot(&self) -> BTreeMap<PathBuf, Vec<u8>> {
        fn walk(root: &Path, dir: &Path, files: &mut BTreeMap<PathBuf, Vec<u8>>) {
            for entry in fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                let kind = fs::symlink_metadata(&path).unwrap().file_type();
                let value = if kind.is_symlink() {
                    format!("link:{:?}", fs::read_link(&path).unwrap()).into_bytes()
                } else if kind.is_dir() {
                    let before = files.len();
                    walk(root, &path, files);
                    if path == root.join(".chrono-harness") && before == files.len() {
                        continue;
                    }
                    b"directory".to_vec()
                } else {
                    fs::read(&path).unwrap()
                };
                files.insert(path.strip_prefix(root).unwrap().into(), value);
            }
        }
        let mut files = BTreeMap::new();
        walk(&self.root, &self.root, &mut files);
        files
    }
}

#[test]
fn init_retains_exact_inputs_and_publishes_one_literal_guide() {
    let host = Host::new();
    let changed = host.init().unwrap();
    assert_eq!(changed.len(), 6);
    let method = fs::read(&host.method).unwrap();
    assert_eq!(host.read(METHOD), method);
    assert_eq!(host.read(CONTEXT), b"");
    assert_eq!(host.read("CLAUDE.md"), expected_guide(&method));
    assert_alias(&host);
    let manifest: serde_json::Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    assert_eq!(manifest["schema_version"], 2);
    assert_eq!(manifest["producer"], "chrono-instructions");
    assert_eq!(manifest["render"], "atomic-rules/relative-alias/v3");
    assert_eq!(
        manifest["catalog"],
        ".chrono-harness/instructions/catalog.json"
    );
    assert_eq!(manifest["host_context"], CONTEXT);
    assert_eq!(
        manifest["outputs"][0],
        serde_json::json!({"id":"root", "path":"CLAUDE.md", "format":"root-guide", "locale":"und", "roots":["legacy.method"]})
    );
}

#[test]
fn repeated_init_and_generate_do_not_write_and_edits_refresh_only_the_guide() {
    let host = Host::new();
    host.init().unwrap();
    let before = host.snapshot();
    let times: Vec<_> = [METHOD, CONTEXT, MANIFEST, "AGENTS.md", "CLAUDE.md"]
        .iter()
        .map(|p| {
            fs::symlink_metadata(host.root.join(p))
                .unwrap()
                .modified()
                .unwrap()
        })
        .collect();
    assert!(host.init().unwrap().is_empty());
    assert!(generate(&host.root).unwrap().is_empty());
    assert_eq!(host.snapshot(), before);
    for (path, time) in [METHOD, CONTEXT, MANIFEST, "AGENTS.md", "CLAUDE.md"]
        .iter()
        .zip(times)
    {
        assert_eq!(
            fs::symlink_metadata(host.root.join(path))
                .unwrap()
                .modified()
                .unwrap(),
            time
        );
    }
    host.write(METHOD, "自主修订的通用方法\n");
    host.write(CONTEXT, "项目事实：仅使用显式登记。\n");
    let changed = generate(&host.root).unwrap();
    assert_eq!(
        changed,
        vec![fs::canonicalize(&host.root).unwrap().join("CLAUDE.md")]
    );
    assert_eq!(host.read("CLAUDE.md"), expected_guide(&host.read(METHOD)));
    assert_alias(&host);
    let edited = host.snapshot();
    assert!(generate(&host.root).unwrap().is_empty());
    assert!(host.init().unwrap_err().contains("init inputs differ"));
    assert_eq!(host.snapshot(), edited);
    assert!(
        init(
            &host.root,
            &host.root.join(METHOD),
            &host.root.join(CONTEXT)
        )
        .unwrap()
        .is_empty()
    );
    host.write(CONTEXT, "context changes do not rewrite the guide");
    assert!(generate(&host.root).unwrap().is_empty());
}

#[test]
fn preserves_unrelated_bytes_and_only_replaces_owned_span() {
    let host = Host::new();
    let prefix = b"host preface\r\n\xff\x00\n";
    let suffix = b"\r\nhost suffix without trailing newline\xfe";
    let mut original = prefix.to_vec();
    original.extend_from_slice(format!("{BEGIN}\r\nstale route\r\n{END}").as_bytes());
    original.extend_from_slice(suffix);
    host.write("AGENTS.md", &original);
    let mut other = prefix.to_vec();
    other.extend_from_slice(format!("{BEGIN}\nother old block\n{END}").as_bytes());
    other.extend_from_slice(suffix);
    host.write("CLAUDE.md", other);
    host.write(".chrono-harness/keep.json", b"host configuration");
    host.init().unwrap();
    let agents = host.read("AGENTS.md");
    assert!(agents.starts_with(prefix));
    assert!(agents.ends_with(suffix));
    assert!(!String::from_utf8_lossy(&agents).contains("stale route"));
    assert_alias(&host);
    assert_eq!(
        host.read(".chrono-harness/keep.json"),
        b"host configuration"
    );
    let before = host.snapshot();
    assert!(generate(&host.root).unwrap().is_empty());
    assert_eq!(host.snapshot(), before);
}

#[test]
fn refreshes_changed_block_and_recreates_absent_entrypoint() {
    let host = Host::new();
    host.init().unwrap();
    host.write(
        "AGENTS.md",
        format!("local\n{BEGIN}\nmanual change inside owned block\n{END}\ntail"),
    );
    fs::remove_file(host.root.join("AGENTS.md")).unwrap();
    assert_eq!(generate(&host.root).unwrap().len(), 2);
    assert_alias(&host);
    assert!(host.read("AGENTS.md").starts_with(b"local\n"));
    assert!(host.read("AGENTS.md").ends_with(b"\ntail"));
    assert!(host.root.join("CLAUDE.md").is_file());
}

#[test]
fn malformed_markers_fail_before_any_write() {
    let cases = [
        BEGIN.to_owned(),
        END.to_owned(),
        format!("{END}\n{BEGIN}"),
        format!("{BEGIN}\n{BEGIN}\n{END}"),
        format!("{BEGIN}\n{END}\n{BEGIN}\n{END}"),
        format!("inline {BEGIN}\n{END}"),
        format!("{BEGIN} extra\n{END}"),
        format!("{BEGIN}\n{END} extra"),
        "<!-- chrono-instructions:broken -->".into(),
    ];
    for bytes in cases {
        let host = Host::new();
        host.write("AGENTS.md", "safe original");
        host.write("CLAUDE.md", &bytes);
        let before = host.snapshot();
        let error = host.init().unwrap_err();
        assert!(error.contains("managed delimiters"), "{bytes:?}: {error}");
        let result = cli_init(&host, None, None);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(
            result.stderr.contains("managed delimiters"),
            "{bytes:?}: {result:?}"
        );
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn invalid_registration_is_rejected_without_repairs_or_output_changes() {
    let host = Host::new();
    host.init().unwrap();
    let original = String::from_utf8(host.read(MANIFEST)).unwrap();
    let cases = [
        "{".to_owned(),
        original.replacen(
            "\"schema_version\": 2",
            "\"schema_version\": 2, \"schema_version\": 2",
            1,
        ),
        original.replacen("\"schema_version\": 2", "\"schema_version\": 99", 1),
        original.replacen(
            "\"schema_version\": 2",
            "\"extra\": true, \"schema_version\": 2",
            1,
        ),
        original.replace("atomic-rules/relative-alias/v3", "atomic-rules/v9"),
        original.replace("\"chrono-instructions\"", "\"different-producer\""),
        original.replace("CLAUDE.md", "AGENTS.md"),
        original.replacen("\"id\": \"root\"", "\"id\": \"root\", \"id\": \"root\"", 1),
        format!("{original} true"),
    ];
    for bytes in cases {
        assert_ne!(bytes, original);
        host.write(MANIFEST, bytes);
        let before = host.snapshot();
        assert!(generate(&host.root).is_err());
        assert_eq!(cli_init(&host, None, None).exit_code, 1);
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn init_never_overwrites_reserved_unregistered_material() {
    for path in [METHOD, CONTEXT, ".chrono-harness/instructions/catalog.json"] {
        let host = Host::new();
        host.write(path, "customized existing source");
        let before = host.snapshot();
        assert!(host.init().unwrap_err().contains("collision"));
        let result = cli_init(&host, None, None);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains("collision"));
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn input_failures_and_absent_registration_are_errors() {
    let host = Host::new();
    assert!(
        generate(&host.root)
            .unwrap_err()
            .contains("missing registration")
    );
    assert!(host.snapshot().is_empty());
    for path in [&host.method, &host.context] {
        let original = fs::read(path).unwrap();
        fs::write(path, [0xff]).unwrap();
        assert!(host.init().unwrap_err().contains("UTF-8"));
        assert!(host.snapshot().is_empty());
        fs::remove_file(path).unwrap();
        assert!(host.init().is_err());
        assert!(host.snapshot().is_empty());
        fs::create_dir(path).unwrap();
        assert!(host.init().unwrap_err().contains("regular input"));
        fs::remove_dir(path).unwrap();
        fs::write(path, original).unwrap();
    }
    let missing = host.temp.path().join("absent host");
    assert!(init(&missing, &host.method, &host.context).is_err());
    assert!(!missing.exists());
    assert!(init(&host.method, &host.method, &host.context).is_err());
}

#[test]
fn generate_reads_both_retained_sources_even_if_guide_is_current() {
    for path in [METHOD, CONTEXT] {
        let host = Host::new();
        host.init().unwrap();
        host.write(path, [0xff]);
        let before = host.snapshot();
        assert!(generate(&host.root).unwrap_err().contains("UTF-8"));
        let result = cli_init(&host, None, None);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains("UTF-8"));
        assert_eq!(host.snapshot(), before);
        fs::remove_file(host.root.join(path)).unwrap();
        let before = host.snapshot();
        assert!(
            generate(&host.root)
                .unwrap_err()
                .contains("registered source is missing")
        );
        let result = cli_init(&host, None, None);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains("registered source is missing"));
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn conflicting_file_types_fail_before_changes() {
    for path in ["AGENTS.md", "CLAUDE.md", MANIFEST, METHOD, CONTEXT] {
        let host = Host::new();
        fs::create_dir_all(host.root.join(path)).unwrap();
        let before = host.snapshot();
        assert!(host.init().unwrap_err().contains("regular file"));
        assert_eq!(cli_init(&host, None, None).exit_code, 1);
        assert_eq!(host.snapshot(), before);
    }
    for path in [".chrono-harness", ".chrono-harness/instructions"] {
        let host = Host::new();
        host.write(path, "file, not directory");
        let before = host.snapshot();
        assert!(host.init().unwrap_err().contains("expected a directory"));
        assert_eq!(cli_init(&host, None, None).exit_code, 1);
        assert_eq!(host.snapshot(), before);
    }
}

#[cfg(unix)]
#[test]
fn recognized_root_alias_is_preserved_and_explicit_input_alias_can_be_selected() {
    use std::ffi::OsStr;
    use std::os::unix::fs::symlink;
    let host = Host::new();
    host.write("CLAUDE.md", "host preface\n");
    symlink("CLAUDE.md", host.root.join("AGENTS.md")).unwrap();
    let selected = host.temp.path().join("selected alias.md");
    symlink(&host.method, &selected).unwrap();
    assert_eq!(init(&host.root, &selected, &host.context).unwrap().len(), 5);
    assert_eq!(
        fs::read_link(host.root.join("AGENTS.md"))
            .unwrap()
            .as_os_str(),
        OsStr::new("CLAUDE.md")
    );
    assert_eq!(host.read("AGENTS.md"), host.read("CLAUDE.md"));
    assert!(host.read("CLAUDE.md").starts_with(b"host preface\n"));
    assert!(generate(&host.root).unwrap().is_empty());
    assert!(host.init().unwrap().is_empty());
    assert!(
        cli_init(&host, None, None)
            .stdout
            .contains("0 file(s) changed")
    );
}

#[cfg(unix)]
#[test]
fn nonliteral_root_aliases_fail_without_changes() {
    use std::os::unix::fs::symlink;
    for target in ["CLAUDE.md/.", "CLAUDE.md/", "./CLAUDE.md"] {
        for registered in [false, true] {
            let host = Host::new();
            if registered {
                host.init().unwrap();
                fs::remove_file(host.root.join("AGENTS.md")).unwrap();
            }
            host.write("CLAUDE.md", "preserve host preface\n");
            symlink(target, host.root.join("AGENTS.md")).unwrap();
            let before = host.snapshot();
            let mut args = vec![
                OsString::from(if registered { "generate" } else { "init" }),
                OsString::from("--host-root"),
                host.root.clone().into_os_string(),
            ];
            if !registered {
                args.extend([
                    OsString::from("--methodology"),
                    host.method.clone().into_os_string(),
                    OsString::from("--host-context"),
                    host.context.clone().into_os_string(),
                ]);
            }
            let result = dispatch(&args);
            assert_eq!(
                result.exit_code, 1,
                "target={target}, registered={registered}"
            );
            assert!(result.stdout.is_empty());
            assert!(result.stderr.contains("only the relative alias"));
            assert_eq!(host.snapshot(), before, "target={target}");
        }
    }
}

#[cfg(unix)]
#[test]
fn unrecognized_or_dangling_aliases_and_linked_storage_are_rejected() {
    use std::os::unix::fs::symlink;
    for (name, target) in [
        ("AGENTS.md", "elsewhere.md"),
        ("CLAUDE.md", "AGENTS.md"),
        ("AGENTS.md", "CLAUDE.md"),
    ] {
        let host = Host::new();
        symlink(target, host.root.join(name)).unwrap();
        let before = host.snapshot();
        assert!(host.init().is_err());
        assert_eq!(host.snapshot(), before);
    }
    for relative in [".chrono-harness", ".chrono-harness/instructions", METHOD] {
        let host = Host::new();
        let destination = host.root.join(relative);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        symlink(&host.method, destination).unwrap();
        let before = host.snapshot();
        assert!(host.init().is_err());
        assert_eq!(host.snapshot(), before);
    }
    let host = Host::new();
    host.write("CLAUDE.md", "shared inode");
    fs::hard_link(host.root.join("CLAUDE.md"), host.root.join("AGENTS.md")).unwrap();
    let before = host.snapshot();
    assert!(host.init().unwrap_err().contains("alias"));
    assert_eq!(host.snapshot(), before);
}

#[cfg(unix)]
#[test]
fn unreadable_inputs_outputs_and_storage_fail_without_publication() {
    use std::os::unix::fs::PermissionsExt;
    let host = Host::new();
    host.init().unwrap();
    for path in [
        &host.method,
        &host.context,
        &host.root.join(METHOD),
        &host.root.join(CONTEXT),
        &host.root.join("CLAUDE.md"),
        &host.root.join(MANIFEST),
    ] {
        let permissions = fs::metadata(path).unwrap().permissions();
        fs::set_permissions(path, fs::Permissions::from_mode(0)).unwrap();
        // Privileged OS users can bypass mode bits; report that condition honestly.
        if fs::read(path).is_ok() {
            fs::set_permissions(path, permissions).unwrap();
            eprintln!("mode-bit unreadability unavailable for privileged test process");
            continue;
        }
        assert!(host.init().is_err());
        if path.starts_with(&host.root) {
            assert!(generate(&host.root).is_err());
            assert_eq!(cli_init(&host, None, None).exit_code, 1);
        }
        fs::set_permissions(path, permissions).unwrap();
    }
    // Real late staging failure, before publication, with existing root files.
    host.write("AGENTS.md", "preserve");
    let before = host.snapshot();
    let permissions = fs::metadata(&host.root).unwrap().permissions();
    fs::set_permissions(&host.root, fs::Permissions::from_mode(0o555)).unwrap();
    let probe_path = host.root.join("directory-write-probe");
    let directory_writable = match fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&probe_path)
    {
        Ok(probe) => {
            drop(probe);
            fs::remove_file(&probe_path).unwrap();
            true
        }
        Err(e) if e.kind() == std::io::ErrorKind::PermissionDenied => false,
        Err(e) => panic!("unexpected directory write probe failure: {e}"),
    };
    let result = generate(&host.root);
    fs::set_permissions(&host.root, permissions).unwrap();
    if directory_writable {
        eprintln!("directory refusal assertion skipped: independent write probe succeeded");
    } else {
        assert!(
            result.is_err(),
            "write probe denied, generation: {result:?}"
        );
        assert_eq!(host.snapshot(), before);
        eprintln!("independent directory write probe denied; generation failed without changes");
    }
}

#[test]
fn late_publication_failure_rolls_back_new_material_and_existing_output_bytes() {
    for after in 0..6 {
        let host = Host::new();
        host.write("AGENTS.md", b"original host\xff");
        host.write("CLAUDE.md", b"original host\xff");
        let before = host.snapshot();
        let failure =
            test_support::init_with_failure(&host.root, &host.method, &host.context, after, None)
                .unwrap_err();
        assert!(failure.contains("injected publication failure"));
        assert!(failure.contains("unrestored=[]"));
        assert_eq!(host.snapshot(), before, "{failure}");
    }
}

#[test]
fn registered_input_requires_one_link_even_if_contents_are_unchanged() {
    let host = Host::new();
    host.init().unwrap();
    let original = host.snapshot();
    let second = host.temp.path().join("second");
    fs::hard_link(host.root.join(METHOD), &second).unwrap();
    let error = generate(&host.root).unwrap_err();
    assert!(
        error.contains("hard-linked retained files/outputs are unsupported"),
        "{error}"
    );
    assert_eq!(host.snapshot(), original);
    fs::remove_file(second).unwrap();
    generate(&host.root).unwrap();
    assert_eq!(host.snapshot(), original);
}

#[test]
fn input_drift_before_commit_rolls_back_without_touching_the_external_edit() {
    thread_local! {
        static EDIT: std::cell::RefCell<Option<(PathBuf, &'static str)>> = const { std::cell::RefCell::new(None) };
    }
    fn replace_input(point: &str) {
        EDIT.with_borrow_mut(|edit| {
            if let Some((path, when)) = edit.as_ref() {
                if point == *when {
                    fs::write(path, "independent edit").unwrap();
                    edit.take();
                }
            }
        });
    }

    for checkpoint in ["prepared", "published-0"] {
        let host = Host::new();
        host.write("CLAUDE.md", "original host");
        let before = host.snapshot();
        EDIT.with_borrow_mut(|edit| *edit = Some((host.method.clone(), checkpoint)));
        let error = test_support::init_with_checkpoint(
            &host.root,
            &host.method,
            &host.context,
            replace_input,
        )
        .unwrap_err();
        assert!(
            error.contains("external input changed after preparation"),
            "{error}"
        );
        assert!(error.contains("unrestored=[]"), "{error}");
        assert_eq!(host.snapshot(), before, "{error}");
        assert_eq!(fs::read(&host.method).unwrap(), b"independent edit");
    }
}

#[test]
fn external_bindings_reject_redirects_to_another_name_for_the_same_inode() {
    use std::os::unix::fs::{MetadataExt, symlink};
    thread_local! {
        static REDIRECT: std::cell::RefCell<Option<(PathBuf, &'static str)>> = const { std::cell::RefCell::new(None) };
    }
    fn redirect(point: &str) {
        REDIRECT.with_borrow_mut(|slot| {
            if let Some((path, when)) = slot.as_ref() {
                if point == *when {
                    fs::remove_file(path).unwrap();
                    symlink("second", path).unwrap();
                    slot.take();
                }
            }
        });
    }
    for checkpoint in ["prepared", "published-0"] {
        let host = Host::new();
        let requested = host.temp.path().join("chosen");
        fs::hard_link(&host.method, host.temp.path().join("second")).unwrap();
        symlink(&host.method, &requested).unwrap();
        let before = host.snapshot();
        let original = fs::metadata(&requested).unwrap();
        REDIRECT.with_borrow_mut(|slot| *slot = Some((requested.clone(), checkpoint)));
        let result =
            test_support::init_with_checkpoint(&host.root, &requested, &host.context, redirect);
        assert!(REDIRECT.with_borrow(Option::is_none));
        let now = fs::metadata(&requested).unwrap();
        assert_eq!((original.dev(), original.ino()), (now.dev(), now.ino()));
        assert_eq!(fs::read_link(&requested).unwrap(), Path::new("second"));
        let error = result.unwrap_err();
        assert!(
            error.contains("external input changed after preparation"),
            "{error}"
        );
        assert!(error.ends_with("unrestored=[]"), "{error}");
        assert_eq!(host.snapshot(), before, "{checkpoint}");
    }
}

#[test]
fn staging_stops_at_the_first_directory_or_file_changed_before_preparation() {
    thread_local! {
        static EDIT: std::cell::RefCell<Option<(PathBuf, bool)>> = const { std::cell::RefCell::new(None) };
        static SEEN: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    }
    fn edit(point: &str) {
        SEEN.with_borrow_mut(|seen| seen.push(point.to_string()));
        if point == "staged-dir-0" {
            let (root, clash) = EDIT.with_borrow_mut(|edit| edit.take().unwrap());
            if clash {
                fs::create_dir_all(root.join(".chrono-harness/instructions")).unwrap();
            }
            fs::write(root.join("CLAUDE.md"), b"external").unwrap();
        }
    }

    for clash in [true, false] {
        let host = Host::new();
        let root = fs::canonicalize(&host.root).unwrap();
        EDIT.with_borrow_mut(|edit| *edit = Some((root.clone(), clash)));
        let error = test_support::init_with_checkpoint(&root, &host.method, &host.context, edit)
            .unwrap_err();
        let seen = SEEN.with_borrow_mut(std::mem::take);
        if clash {
            assert_eq!(seen, ["staged-dir-0"]);
            assert!(
                error.ends_with("instructions: directory destination changed during preparation")
            );
            assert!(root.join(".chrono-harness/instructions").is_dir());
        } else {
            assert_eq!(
                seen,
                [
                    "staged-dir-0",
                    "staged-dir-1",
                    "staged-file-0",
                    "staged-file-1",
                    "staged-file-2"
                ]
            );
            assert!(error.ends_with("CLAUDE.md: destination changed during preparation"));
            assert!(!root.join(".chrono-harness").exists());
        }
        assert_eq!(host.read("CLAUDE.md"), b"external");
        assert!(!root.join(MANIFEST).exists());
        assert!(!root.join("AGENTS.md").is_symlink());
        assert!(!root.join(CONTEXT).exists() && !root.join(METHOD).exists());
        assert_eq!(
            fs::read_dir(&root).unwrap().count(),
            if clash { 2 } else { 1 }
        );
    }
}

#[test]
fn installation_rejects_changed_objects_before_overwriting_the_destination() {
    thread_local! {
        static INPUT: std::cell::RefCell<Option<(PathBuf, &'static str)>> = const { std::cell::RefCell::new(None) };
    }
    fn change(point: &str) {
        INPUT.with_borrow_mut(|slot| {
            let Some((root, kind)) = slot.as_ref() else {
                return;
            };
            let target = root.join("CLAUDE.md");
            match (*kind, point) {
                ("new inode", "prepared") => {
                    fs::rename(&target, root.join("saved")).unwrap();
                    fs::write(&target, b"original").unwrap();
                }
                ("new bytes", "prepared") => fs::write(&target, b"external").unwrap(),
                (
                    "staged bytes" | "missing backup" | "changed backup" | "replaced backup"
                    | "mode backup",
                    "prepared",
                ) => {
                    use std::os::unix::fs::PermissionsExt;
                    let stage = fs::read_dir(root)
                        .unwrap()
                        .map(|e| e.unwrap().path())
                        .find(|p| {
                            p.file_name()
                                .unwrap()
                                .to_string_lossy()
                                .starts_with(".chrono-instructions-")
                        })
                        .unwrap();
                    let backup = stage.join("original-3");
                    match *kind {
                        "staged bytes" => fs::write(stage.join("next-3"), b"unexpected").unwrap(),
                        "missing backup" => fs::remove_file(backup).unwrap(),
                        "changed backup" => fs::write(backup, b"switched").unwrap(),
                        "mode backup" => {
                            let mode = fs::metadata(&backup).unwrap().permissions().mode() ^ 0o100;
                            fs::set_permissions(backup, fs::Permissions::from_mode(mode & 0o777))
                                .unwrap();
                        }
                        _ => {
                            let permissions = fs::metadata(&backup).unwrap().permissions();
                            fs::rename(&backup, stage.join("moved")).unwrap();
                            fs::write(&backup, b"original").unwrap();
                            fs::set_permissions(backup, permissions).unwrap();
                        }
                    }
                    if kind.ends_with("backup") {
                        // Force a later failure if the original was already overwritten.
                        fs::remove_file(stage.join("next-4")).unwrap();
                    }
                }
                ("created parent", "published-dir-1") | ("existing parent", "prepared") => {
                    let parent = root.join(".chrono-harness/instructions");
                    fs::rename(&parent, root.join("moved")).unwrap();
                    fs::create_dir(&parent).unwrap();
                    fs::write(parent.join("external"), b"untouched").unwrap();
                }
                _ => return,
            }
            slot.take();
        });
    }
    for kind in [
        "new inode",
        "new bytes",
        "staged bytes",
        "missing backup",
        "changed backup",
        "replaced backup",
        "mode backup",
        "created parent",
        "existing parent",
    ] {
        let host = Host::new();
        let root = host.root.canonicalize().unwrap();
        host.write("CLAUDE.md", b"original");
        let original = fs::metadata(root.join("CLAUDE.md")).unwrap();
        if kind == "existing parent" {
            fs::create_dir_all(root.join(".chrono-harness/instructions")).unwrap();
        }
        INPUT.with_borrow_mut(|slot| *slot = Some((root.clone(), kind)));
        let error = test_support::init_with_checkpoint(&root, &host.method, &host.context, change)
            .unwrap_err();
        assert!(INPUT.with_borrow(Option::is_none), "{kind}");
        let reason = match kind {
            "existing parent" => "original publication parent changed",
            "created parent" => "created publication parent changed",
            _ => "staging/destination drift",
        };
        assert!(error.contains(reason), "{kind}: {error}");
        assert!(!root.join(MANIFEST).exists() && !root.join("AGENTS.md").exists());
        assert_eq!(
            host.read("CLAUDE.md"),
            if kind == "new bytes" {
                b"external"
            } else {
                b"original"
            }
        );
        if kind.ends_with("parent") {
            assert_eq!(
                host.read(".chrono-harness/instructions/external"),
                b"untouched"
            );
            assert!(!root.join(METHOD).exists());
        } else if kind == "staged bytes" || kind.ends_with("backup") {
            use std::os::unix::fs::MetadataExt;
            let current = fs::metadata(root.join("CLAUDE.md")).unwrap();
            assert_eq!(
                (current.dev(), current.ino()),
                (original.dev(), original.ino()),
                "{kind}"
            );
            assert!(!root.join(".chrono-harness").exists(), "{kind}");
            assert!(
                error.starts_with(&format!("{}:", root.join("CLAUDE.md").display())),
                "{error}"
            );
            assert!(error.ends_with("unrestored=[]"), "{error}");
        } else {
            let (_, stage) = error
                .rsplit_once("; original staging retained at ")
                .unwrap();
            let original = Path::new(stage).join("original-3");
            assert!(error.contains(&format!("original retained at {}", original.display())));
            assert_eq!(fs::read(original).unwrap(), b"original");
        }
    }
}

#[test]
fn failed_publication_lists_only_installed_files_in_reverse_order_and_keeps_parents() {
    let host = Host::new();
    let root = fs::canonicalize(&host.root).unwrap();
    let error = test_support::init_with_failure(&root, &host.method, &host.context, 3, Some(1))
        .unwrap_err();
    let context = root.join(CONTEXT);
    let files = [
        root.join(METHOD),
        context.clone(),
        root.join(".chrono-harness/instructions/catalog.json"),
    ];
    let expected = format!(
        "{}: injected publication failure; published={files:?}; unrestored=[{context:?}]; recovery=",
        root.join("CLAUDE.md").display()
    );
    assert!(error.starts_with(&expected), "{error}");
    assert!(error.contains(&format!("{}: injected rollback failure", context.display())));
    assert!(!error.contains("original retained at"));
    assert_eq!(fs::read(context).unwrap(), fs::read(&host.context).unwrap());
    assert!(!files[0].exists() && !files[2].exists());
    assert!(!root.join(MANIFEST).exists());
}

#[test]
fn changed_destinations_preserve_each_original_and_report_both_conflicts() {
    thread_local! {
        static ROOT: std::cell::RefCell<Option<PathBuf>> = const { std::cell::RefCell::new(None) };
    }
    fn change_guides(point: &str) {
        if point == "published-4" {
            let root = ROOT.with_borrow_mut(|p| p.take().unwrap());
            fs::remove_file(root.join("AGENTS.md")).unwrap();
            fs::write(root.join("AGENTS.md"), b"new owner").unwrap();
            fs::write(root.join("CLAUDE.md"), b"changed guide").unwrap();
        }
    }
    let host = Host::new();
    host.write("CLAUDE.md", b"original");
    host.write("AGENTS.md", b"original");
    let root = fs::canonicalize(&host.root).unwrap();
    ROOT.with_borrow_mut(|p| *p = Some(root.clone()));
    let error =
        test_support::init_with_checkpoint(&root, &host.method, &host.context, change_guides)
            .unwrap_err();
    let conflicts = [root.join("AGENTS.md"), root.join("CLAUDE.md")];
    assert!(error.starts_with("published="), "{error}");
    assert!(
        error.contains(&format!("unrestored={conflicts:?}")),
        "{error}"
    );
    let (_, retained) = error
        .rsplit_once("; original staging retained at ")
        .unwrap();
    let mut previous = 0;
    for i in [4, 3] {
        let backup = Path::new(retained).join(format!("original-{i}"));
        let at = error
            .find(&format!("original retained at {}", backup.display()))
            .unwrap();
        assert!(at > previous, "{error}");
        previous = at;
        assert_eq!(fs::read(backup).unwrap(), b"original");
    }
    assert_eq!(host.read("AGENTS.md"), b"new owner");
    assert_eq!(host.read("CLAUDE.md"), b"changed guide");
    assert!(root.join(MANIFEST).is_file());
}

#[test]
fn incomplete_rollback_identifies_exact_unrestored_path_and_retains_original() {
    let host = Host::new();
    host.write("AGENTS.md", "original host");
    host.write("CLAUDE.md", "original host");
    let failure =
        test_support::init_with_failure(&host.root, &host.method, &host.context, 5, Some(4))
            .unwrap_err();
    let expected = format!(
        "unrestored=[{:?}]",
        fs::canonicalize(&host.root).unwrap().join("AGENTS.md")
    );
    assert!(failure.contains(&expected), "{failure}");
    assert!(failure.contains("original retained at"));
    assert_eq!(host.read("CLAUDE.md"), b"original host");
    assert!(!host.root.join(".chrono-harness/instructions").exists());
    let mut backups = Vec::new();
    for attempt in fs::read_dir(&host.root).unwrap().filter(|e| {
        e.as_ref()
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".chrono-instructions-")
    }) {
        for member in fs::read_dir(attempt.unwrap().path()).unwrap() {
            let member = member.unwrap();
            if member
                .file_name()
                .to_string_lossy()
                .starts_with("original-")
            {
                backups.push(member.path());
            }
        }
    }
    backups.retain(|p| {
        failure.contains(p.to_str().unwrap())
            || failure.contains(p.canonicalize().unwrap().to_str().unwrap())
    });
    assert_eq!(backups.len(), 1);
    assert_eq!(fs::read(&backups[0]).unwrap(), b"original host");
    assert!(failure.contains(&backups[0].display().to_string()));
    assert!(
        fs::symlink_metadata(host.root.join("AGENTS.md"))
            .unwrap()
            .file_type()
            .is_symlink()
    );
    fs::rename(&backups[0], host.root.join("AGENTS.md")).unwrap();
    assert!(
        fs::symlink_metadata(host.root.join("AGENTS.md"))
            .unwrap()
            .file_type()
            .is_file()
    );
    assert_eq!(host.read("AGENTS.md"), b"original host");
    host.init().unwrap();
    assert_alias(&host);
}

#[cfg(unix)]
#[test]
fn replacement_and_rollback_preserve_regular_file_permissions() {
    use std::os::unix::fs::PermissionsExt;
    let host = Host::new();
    host.write("AGENTS.md", "original");
    fs::set_permissions(
        host.root.join("AGENTS.md"),
        fs::Permissions::from_mode(0o640),
    )
    .unwrap();
    test_support::init_with_failure(&host.root, &host.method, &host.context, 5, None).unwrap_err();
    assert_eq!(
        fs::metadata(host.root.join("AGENTS.md"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o640
    );
    host.init().unwrap();
    assert_eq!(
        fs::metadata(host.root.join("AGENTS.md"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777,
        0o640
    );
}

#[test]
fn cli_localizes_guidance_without_translating_data_or_changing_status() {
    let call = |words: &[&str], locale: &str| {
        let args = words.iter().map(OsString::from).collect::<Vec<_>>();
        test_support::dispatch_in(&args, Some(locale.as_ref()), |_| {
            panic!("unexpected download")
        })
    };
    for (locale, heading, hint) in [
        ("en", "Usage:", "Check the command"),
        ("zh-CN", "用法：", "请用 --help"),
    ] {
        let help = call(&["--help"], locale);
        assert_eq!(help.exit_code, 0);
        assert!(help.stdout.starts_with(heading));
        assert!(help.stdout.contains("CHRONO_INSTRUCTIONS_LOCALE"));
        let invalid = call(&["generate"], locale);
        assert_eq!(invalid.exit_code, 2);
        assert!(invalid.stderr.starts_with("E_USAGE:"));
        assert!(invalid.stderr.contains(hint));
    }
    let bad = call(&["publish-rules", "--locale", "missing"], "zh-CN");
    assert_eq!(bad.exit_code, 1);
    assert!(bad.stderr.starts_with("E_RULES: 导出失败"));
    assert!(bad.stdout.is_empty());
    let host = Host::new();
    let root = host.root.to_str().unwrap();
    let failure = call(&["generate", "--host-root", root], "zh-CN");
    assert_eq!(failure.exit_code, 1);
    assert!(failure.stderr.starts_with("E_GENERATION: 生成失败"));
    assert!(failure.stderr.contains(MANIFEST));
    let init = call(&["init", "--host-root", root, "--locale", "en"], "zh-CN");
    assert_eq!(init.exit_code, 0);
    assert!(init.stdout.contains("未运行判官"));
    for op in ["--version", "event-regex", "publish-rules"] {
        let en = call(&[op], "en");
        let zh = call(&[op], "zh-CN");
        assert_eq!((en.exit_code, zh.exit_code), (0, 0));
        assert_eq!(en.stdout, zh.stdout);
    }
}

#[test]
fn cli_usage_generation_errors_and_success_have_distinct_exit_contracts() {
    let args = |words: &[&str]| words.iter().map(OsString::from).collect::<Vec<_>>();
    for words in [vec![], vec!["help"], vec!["--help"], vec!["--version"]] {
        let output = dispatch(&args(&words));
        assert_eq!(output.exit_code, 0);
        assert!(output.stderr.is_empty());
    }
    for words in [
        vec!["unknown"],
        vec!["generate"],
        vec!["init"],
        vec!["init", "--methodology", "method.md"],
        vec!["init", "--host-root", ".", "--methodology"],
        vec!["init", "--host-root", ".", "--host-context", ""],
        vec!["init", "--host-root", ".", "--unknown", "value"],
        vec![
            "init",
            "--host-root",
            ".",
            "--methodology",
            "a",
            "--methodology",
            "b",
        ],
        vec![
            "init",
            "--host-root",
            ".",
            "--host-context",
            "a",
            "--host-context",
            "b",
        ],
        vec!["generate", "--host-root"],
        vec!["generate", "--host-root", ""],
        vec!["generate", "--host-root", ".", "--host-root", "."],
        vec!["generate", "--host-root", ".", "--methodology", "method.md"],
        vec!["--help", "extra"],
    ] {
        let output = dispatch(&args(&words));
        assert_eq!(output.exit_code, 2, "{words:?}");
        assert!(output.stdout.is_empty());
    }
    let host = Host::new();
    let generate_args = vec![
        "generate".into(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
    ];
    let failure = dispatch(&generate_args);
    assert_eq!(failure.exit_code, 1);
    assert!(failure.stdout.is_empty());
    assert!(failure.stderr.contains("E_GENERATION"));
    let output = dispatch(&[
        "init".into(),
        "--host-context".into(),
        host.context.clone().into_os_string(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
        "--methodology".into(),
        host.method.clone().into_os_string(),
    ]);
    assert_eq!(output.exit_code, 0, "{output:?}");
    assert!(output.stdout.contains("6 file(s) changed"));
    let output = dispatch(&generate_args);
    assert_eq!(output.exit_code, 0);
    assert!(output.stdout.contains("0 file(s) changed"));
}

#[test]
fn cli_runtime_uses_the_selected_host_and_public_diagnostics_command() {
    let host = Host::new();
    let args = vec![
        "generate".into(),
        "--host-root".into(),
        host.root.clone().into_os_string(),
    ];
    assert!(command_log::command(&args, 812).unwrap().is_none());
    host.write(".chrono-harness/logging.json", b"{}");
    let command = command_log::command(&args, 812).unwrap().unwrap();
    assert_eq!(command.get_program(), "chrono-diagnostics");
    let expected: Vec<OsString> = vec![
        "cli-events-v1".into(),
        host.root.canonicalize().unwrap().into_os_string(),
        "chrono-instructions".into(),
        "generate".into(),
        "812".into(),
    ];
    assert_eq!(command.get_args().collect::<Vec<_>>(), expected);
    assert_eq!(
        dispatch(&["--version".into()]).stdout,
        release_version_line()
    );
}

#[cfg(unix)]
#[test]
fn cli_runtime_preserves_non_directory_logging_configuration_errors() {
    let root = tempfile::tempdir().unwrap();
    let host_root = root.path().join("host-root");
    fs::write(&host_root, b"file").unwrap();
    let args = vec![
        "generate".into(),
        "--host-root".into(),
        host_root.into_os_string(),
    ];
    let error = command_log::command(&args, 812).unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::NotADirectory);
}

#[test]
fn startup_errors_never_dispatch_an_unlogged_command() {
    use std::io::ErrorKind;
    let result = command_log::configured(
        Err::<(), _>(ErrorKind::PermissionDenied),
        |error| *error == ErrorKind::NotFound,
        || -> Result<(), _> { panic!("built after failed lookup") },
    );
    let unavailable = command_log::dispatch_session(
        result,
        || -> Result<u8, _> { panic!("ignored failed lookup") },
        |_| panic!("spawned after failed lookup"),
    );
    assert_eq!(unavailable, Err(ErrorKind::PermissionDenied));
    let absent = command_log::configured(
        Err::<(), _>(ErrorKind::NotFound),
        |error| *error == ErrorKind::NotFound,
        || -> Result<(), _> { panic!("built without configuration") },
    );
    let direct = command_log::dispatch_session(
        absent,
        || Ok(1u8),
        |_| panic!("spawned without configuration"),
    );
    assert_eq!(direct, Ok(1));
    let configured = command_log::configured(
        Ok::<_, ErrorKind>(()),
        |_| panic!("tested an absent error"),
        || Ok(812u32),
    );
    let failed = command_log::dispatch_session(
        configured,
        || panic!("retried without logging"),
        |pid| {
            assert_eq!(pid, 812);
            Err::<u8, _>(ErrorKind::BrokenPipe)
        },
    );
    assert_eq!(failed, Err(ErrorKind::BrokenPipe));
    let bad_root = command_log::configured(
        Ok::<_, ErrorKind>(()),
        |_| panic!("tested an absent error"),
        || Err::<(), _>(ErrorKind::InvalidInput),
    );
    assert_eq!(bad_root, Err(ErrorKind::InvalidInput));
}

#[test]
fn diagnostics_selects_the_first_complete_host_pair() {
    assert_eq!(command_log::host(&[]), Path::new("."));
    assert_eq!(
        command_log::host(&["generate".into(), "--host-root".into()]),
        Path::new(".")
    );
    let args = [
        "--host-root".into(),
        "first".into(),
        "--host-root".into(),
        "second".into(),
    ];
    assert_eq!(command_log::host(&args), Path::new("first"));
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        let value = OsString::from_vec(vec![0xff, b'a']);
        let args = ["rules".into(), "--host-root".into(), value.clone()];
        assert_eq!(command_log::host(&args), Path::new(&value));
    }
}

#[test]
fn ready_requires_a_whole_acknowledgement_within_the_read_limit() {
    let ack = b"{\"ready\":true}\n";
    let mut line = vec![b' '; 256 - ack.len()];
    line.extend_from_slice(ack);
    assert!(command_log::ready(&line[..]).is_ok());
    line.insert(0, b' ');
    assert!(command_log::ready(&line[..]).is_err());
    for row in [
        &b"{\"ready\":false}\n"[..],
        b"{\"ready\":true,\"extra\":0}\n",
        b"{not JSON}\n",
        b"{\"ready\":true}",
        b"",
    ] {
        assert!(command_log::ready(row).is_err(), "{row:?}");
    }
}

#[test]
fn diagnostic_and_terminal_records_stop_at_the_first_failed_byte() {
    use std::io::{self, Write};
    struct Limited {
        bytes: Vec<u8>,
        limit: usize,
        failed: bool,
    }
    impl Write for Limited {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            assert!(!self.failed, "wrote again after a failed record");
            let n = bytes.len().min(self.limit - self.bytes.len());
            if n == 0 && !bytes.is_empty() {
                self.failed = true;
                return Err(io::ErrorKind::BrokenPipe.into());
            }
            self.bytes.extend_from_slice(&bytes[..n]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    for (message, expected) in [
        ("", "{\"exit_code\":255}\n"),
        (" \n", "{\"diagnostic\":\"\"}\n{\"exit_code\":255}\n"),
        (
            "异常\nline\t",
            "{\"diagnostic\":\"异常\\nline\"}\n{\"exit_code\":255}\n",
        ),
    ] {
        for limit in 0..=expected.len() {
            let mut pipe = Limited {
                bytes: Vec::new(),
                limit,
                failed: false,
            };
            let result = command_log::complete(&mut pipe, message, 255);
            assert_eq!(pipe.bytes, expected.as_bytes()[..limit]);
            assert_eq!(pipe.failed, limit < expected.len());
            if pipe.failed {
                assert!(result.is_err());
            } else {
                result.unwrap();
            }
        }
    }
}

#[test]
fn output_failure_stops_before_stderr_and_preserves_each_stream() {
    use std::cell::RefCell;
    for (out_ok, err_ok, expected) in [
        (false, true, false),
        (true, false, false),
        (true, true, true),
    ] {
        let written = RefCell::new(Vec::new());
        let ok = command_log::write_streams(
            b"stdout",
            b"stderr",
            |bytes| {
                written.borrow_mut().extend_from_slice(bytes);
                out_ok
            },
            |bytes| {
                written.borrow_mut().extend_from_slice(bytes);
                err_ok
            },
        );
        assert_eq!(ok, expected);
        let bytes: &[u8] = if out_ok { b"stdoutstderr" } else { b"stdout" };
        assert_eq!(written.into_inner(), bytes);
    }
}

#[test]
fn public_log_session_preserves_command_streams_and_joins_every_started_process() {
    use std::cell::Cell;
    use std::io;
    let ack = b"{\"ready\":true}\n";
    for (diagnostic, business, status, expected) in [
        ("", 0, Some(0), Some(0)),
        ("failed\n", 1, Some(1), Some(1)),
        ("", 0, Some(2), Some(2)),
        ("failed\n", 1, None, None),
        ("", 0, Some(42), None),
    ] {
        let mut input = Vec::new();
        let joined = Cell::new(false);
        let (out, exit) = command_log::communicate(
            &mut input,
            &ack[..],
            || {
                joined.set(true);
                Ok(status)
            },
            || chrono_instructions::CliOutput {
                exit_code: business,
                stdout: "machine bytes\n".into(),
                stderr: diagnostic.into(),
            },
        )
        .ok()
        .unwrap();
        assert!(joined.get());
        assert_eq!(
            (out.stdout.as_str(), out.stderr.as_str(), out.exit_code),
            ("machine bytes\n", diagnostic, business)
        );
        assert_eq!(exit.ok(), expected);
        let events: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&input)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        let mut expected = Vec::new();
        if !diagnostic.is_empty() {
            expected.push(serde_json::json!({"diagnostic":"failed"}));
        }
        expected.push(serde_json::json!({"exit_code":business}));
        assert_eq!(events, expected);
    }
    for (data, status) in [
        (&b""[..], Some(2)),
        (&b"null\n"[..], Some(0)),
        (&ack[..ack.len() - 1], None),
    ] {
        let joined = Cell::new(false);
        let result = command_log::communicate(
            Vec::new(),
            data,
            || {
                joined.set(true);
                Ok(status)
            },
            || panic!("business started before ready"),
        );
        assert!(joined.get());
        assert!(matches!(result, Err(command_log::StartError::Reported)) == (status == Some(2)));
        assert!(result.is_err());
    }
    struct Closed;
    impl io::Write for Closed {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::ErrorKind::BrokenPipe.into())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let joined = Cell::new(false);
    let (out, result) = command_log::communicate(
        Closed,
        &ack[..],
        || {
            joined.set(true);
            Ok(Some(2))
        },
        || dispatch(&["--version".into()]),
    )
    .ok()
    .unwrap();
    assert!(joined.get());
    assert_eq!(out.stdout, release_version_line());
    assert_eq!(result.unwrap_err().kind(), io::ErrorKind::BrokenPipe);

    // A failed wait is observable unless the earlier write already failed.
    let waits = Cell::new(0);
    let failed_wait = || {
        waits.set(waits.get() + 1);
        Err(io::Error::from(io::ErrorKind::Interrupted))
    };
    let work = || dispatch(&["--version".into()]);
    let failed_start = command_log::communicate(Vec::new(), &b""[..], failed_wait, || {
        panic!("business started before ready")
    });
    assert!(
        matches!(failed_start, Err(command_log::StartError::Transport(error))
        if error.kind() == io::ErrorKind::Interrupted)
    );
    let (_, waited) = command_log::communicate(Vec::new(), &ack[..], failed_wait, work)
        .ok()
        .unwrap();
    assert_eq!(waited.unwrap_err().kind(), io::ErrorKind::Interrupted);
    let (_, first) = command_log::communicate(Closed, &ack[..], failed_wait, work)
        .ok()
        .unwrap();
    assert_eq!(first.unwrap_err().kind(), io::ErrorKind::BrokenPipe);
    assert_eq!(waits.get(), 3);
}

#[cfg(unix)]
#[test]
fn cli_accepts_os_path_arguments_without_lossy_conversion() {
    use std::os::unix::ffi::OsStringExt;
    let host = Host::new();
    let root = host
        .temp
        .path()
        .join(OsString::from_vec(b"host-\xff".to_vec()));
    let supported = fs::create_dir(&root).is_ok();
    let output = dispatch(&[
        "init".into(),
        "--host-root".into(),
        root.clone().into_os_string(),
        "--methodology".into(),
        host.method.clone().into_os_string(),
        "--host-context".into(),
        host.context.clone().into_os_string(),
    ]);
    if supported {
        assert_eq!(output.exit_code, 0, "{output:?}");
        assert!(root.join("AGENTS.md").is_file());
    } else {
        assert_eq!(output.exit_code, 1, "{output:?}");
        assert!(output.stdout.is_empty());
    }
}

#[test]
fn default_init_ships_exact_core_empty_context_and_sole_agents_donor() {
    let host = Host::new();
    let asset =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../assets/instructions/catalog.json");
    host.write("AGENTS.md", b"existing agents\r\n");
    host.write(".chrono-harness/unrelated.json", b"keep this");
    fs::remove_file(&host.method).unwrap();
    fs::remove_file(&host.context).unwrap();
    let result = cli_init(&host, None, None);
    assert_eq!(result.exit_code, 0, "{result:?}");
    assert!(result.stdout.contains("5 file(s) changed"));
    assert_eq!(
        host.read(".chrono-harness/instructions/catalog.json"),
        fs::read(&asset).unwrap()
    );
    assert!(!host.root.join(METHOD).exists());
    assert_eq!(host.read(CONTEXT), b"");
    assert_eq!(
        host.read("CLAUDE.md"),
        [b"existing agents\r\n".as_slice(), &fresh_default_guide()].concat()
    );
    assert_alias(&host);
    assert_eq!(host.read(".chrono-harness/unrelated.json"), b"keep this");
}

#[test]
fn init_overrides_are_independent_and_retain_exact_selected_bytes() {
    for (method, context) in [(true, false), (false, true), (true, true)] {
        let host = Host::new();
        fs::write(&host.context, "\u{feff}deliberate host facts\r\n").unwrap();
        let result = cli_init(
            &host,
            method.then_some(&host.method),
            context.then_some(&host.context),
        );
        assert_eq!(result.exit_code, 0, "{result:?}");
        if method {
            assert_eq!(host.read(METHOD), fs::read(&host.method).unwrap());
        } else {
            assert!(!host.root.join(METHOD).exists());
            assert_eq!(host.read("CLAUDE.md"), fresh_default_guide());
        }
        assert_eq!(
            host.read(CONTEXT),
            if context {
                fs::read(&host.context).unwrap()
            } else {
                vec![]
            }
        );
    }
}

#[test]
fn default_reinit_retains_custom_sources_without_writes() {
    for selected in [false, true] {
        let host = Host::new();
        if selected {
            host.init().unwrap();
        } else {
            assert_eq!(cli_init(&host, None, None).exit_code, 0);
        }
        for customized in [false, true] {
            if customized {
                if selected {
                    host.write(METHOD, "customized method after installation\r\n");
                } else {
                    let path = ".chrono-harness/instructions/catalog.json";
                    let mut cat: serde_json::Value =
                        serde_json::from_slice(&host.read(path)).unwrap();
                    cat["atoms"][0]["variants"][0]["source"]["text"] =
                        serde_json::json!("customized goal atom\r\n");
                    host.write(path, serde_json::to_vec(&cat).unwrap());
                }
                host.write(CONTEXT, "customized context after installation");
                let manifest: serde_json::Value =
                    serde_json::from_slice(&host.read(MANIFEST)).unwrap();
                host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
                assert_eq!(generate(&host.root).unwrap().len(), 1);
            }
            let before = host.snapshot();
            let times: Vec<_> = before
                .keys()
                .map(|p| {
                    fs::symlink_metadata(host.root.join(p))
                        .unwrap()
                        .modified()
                        .unwrap()
                })
                .collect();
            let result = cli_init(&host, None, None);
            assert_eq!(result.exit_code, 0, "{result:?}");
            assert!(result.stdout.contains("0 file(s) changed"));
            assert_eq!(host.snapshot(), before);
            for (path, time) in before.keys().zip(times) {
                assert_eq!(
                    fs::symlink_metadata(host.root.join(path))
                        .unwrap()
                        .modified()
                        .unwrap(),
                    time
                );
            }
        }
    }
}

#[test]
fn registered_init_compares_only_explicit_overrides_and_never_overwrites_conflicts() {
    let host = Host::new();
    host.init().unwrap();
    host.write(METHOD, "custom method\r\n");
    host.write(CONTEXT, "custom context\r\n");
    assert_eq!(generate(&host.root).unwrap().len(), 1);
    let before = host.snapshot();
    for path in [METHOD, CONTEXT] {
        let retained = host.root.join(path);
        let method = (path == METHOD).then_some(retained.as_path());
        let context = (path == CONTEXT).then_some(retained.as_path());
        let result = cli_init(&host, method, context);
        assert_eq!(result.exit_code, 0, "{result:?}");
        assert!(result.stdout.contains("0 file(s) changed"));
    }
    for (method, context) in [
        (Some(host.method.as_path()), None),
        (None, Some(host.context.as_path())),
        (Some(host.method.as_path()), Some(host.context.as_path())),
    ] {
        let result = cli_init(&host, method, context);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains("init inputs differ"));
        assert!(
            result
                .stderr
                .contains("edit retained sources deliberately and use generate")
        );
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn each_optional_external_input_still_requires_readable_regular_utf8_bytes() {
    for registered in [false, true] {
        for method in [false, true] {
            let host = Host::new();
            if registered {
                host.init().unwrap();
            }
            let before = host.snapshot();
            let path = if method { &host.method } else { &host.context };
            fs::remove_file(path).unwrap();
            for kind in ["missing", "directory", "invalid-utf8"] {
                match kind {
                    "directory" => fs::create_dir(path).unwrap(),
                    "invalid-utf8" => {
                        fs::remove_dir(path).unwrap();
                        fs::write(path, [0xff]).unwrap();
                    }
                    _ => {}
                }
                let result = cli_init(&host, method.then_some(path), (!method).then_some(path));
                assert_eq!(result.exit_code, 1, "{kind}: {result:?}");
                assert!(result.stdout.is_empty());
                assert_eq!(host.snapshot(), before);
            }
        }
    }
}

#[test]
fn exact_method_bytes_survive_framing_edits_and_init_refresh() {
    for method in [
        b"".as_slice(),
        b"plain",
        b"lines\r\n\r\n",
        "\u{feff}首行\r\n末行".as_bytes(),
    ] {
        let host = Host::new();
        fs::write(&host.method, method).unwrap();
        host.init().unwrap();
        assert_eq!(host.read(METHOD), method);
        assert_eq!(host.read("CLAUDE.md"), expected_guide(method));
        assert_alias(&host);
        let edited = [method, b"\nnext version without final newline"].concat();
        host.write(METHOD, &edited);
        let result = cli_init(&host, None, None);
        assert_eq!(result.exit_code, 0, "{result:?}");
        assert!(result.stdout.contains("1 file(s) changed"));
        assert_eq!(host.read("CLAUDE.md"), expected_guide(&edited));
        assert!(generate(&host.root).unwrap().is_empty());
    }
}

#[test]
fn reserved_method_prefix_is_rejected_before_publication() {
    for method in [
        BEGIN.to_owned(),
        END.to_owned(),
        "inline <!-- chrono-instructions-invalid".into(),
    ] {
        for registered in [false, true] {
            let host = Host::new();
            if registered {
                host.init().unwrap();
                host.write(METHOD, &method);
            }
            fs::write(&host.method, &method).unwrap();
            let before = host.snapshot();
            assert!(host.init().unwrap_err().contains("reserved marker prefix"));
            if registered {
                assert!(
                    generate(&host.root)
                        .unwrap_err()
                        .contains("reserved marker prefix")
                );
                assert_eq!(cli_init(&host, None, None).exit_code, 1);
            }
            assert_eq!(host.snapshot(), before);
        }
    }
    // Context is not embedded, so the restriction does not apply there.
    let host = Host::new();
    fs::write(&host.context, BEGIN).unwrap();
    host.init().unwrap();
    assert_eq!(host.read(CONTEXT), BEGIN.as_bytes());
    assert!(generate(&host.root).unwrap().is_empty());
}

#[test]
fn roots_convert_only_when_prospective_whole_bytes_agree() {
    for roots in [
        vec![],
        vec!["AGENTS.md"],
        vec!["CLAUDE.md"],
        vec!["AGENTS.md", "CLAUDE.md"],
    ] {
        let host = Host::new();
        for name in &roots {
            host.write(name, b"host text without newline\xff");
        }
        host.init().unwrap();
        assert_alias(&host);
        let expected = if roots.is_empty() {
            expected_guide(&host.read(METHOD))
        } else {
            [
                b"host text without newline\xff\n".as_slice(),
                &expected_guide(&host.read(METHOD)),
            ]
            .concat()
        };
        assert_eq!(host.read("CLAUDE.md"), expected);
        assert!(generate(&host.root).unwrap().is_empty());
    }
    for (registered, agents_text, claude_text) in [
        (false, "agent-specific text", "claude-specific text"),
        (true, "agent-specific text", "claude-specific text"),
        (false, "repo-specific A", "repo-specific B"),
        (true, "repo-specific A", "repo-specific B"),
    ] {
        let host = Host::new();
        if registered {
            host.init().unwrap();
            fs::remove_file(host.root.join("AGENTS.md")).unwrap();
        }
        host.write("AGENTS.md", agents_text.as_bytes());
        host.write("CLAUDE.md", claude_text.as_bytes());
        let before = host.snapshot();
        let failure = if registered {
            generate(&host.root)
        } else {
            host.init()
        }
        .unwrap_err();
        assert!(failure.contains("AGENTS.md") && failure.contains("CLAUDE.md"));
        assert!(failure.contains("consolidate"));
        assert_eq!(host.snapshot(), before);
        assert_eq!(cli_init(&host, None, None).exit_code, 1);
        assert_eq!(host.snapshot(), before);
        // Explicit consolidation preserves both original texts; retry can finish.
        let consolidated = format!("{agents_text}\n{claude_text}");
        host.write("CLAUDE.md", consolidated.as_bytes());
        fs::remove_file(host.root.join("AGENTS.md")).unwrap();
        assert_eq!(cli_init(&host, None, None).exit_code, 0);
        assert_alias(&host);
        assert!(
            host.read("CLAUDE.md")
                .starts_with(format!("{consolidated}\n").as_bytes())
        );
    }
}

#[test]
fn unsupported_manifest_preserves_unmanaged_sources_and_roots() {
    for init_command in [false, true] {
        let host = Host::new();
        host.write(METHOD, fs::read(&host.method).unwrap());
        host.write(CONTEXT, b"deliberate nonempty context\r\n");
        host.write(
            MANIFEST,
            serde_json::to_vec(&serde_json::json!({
                "schema_version": 1,
                "producer": "chrono-instructions/0.1.0",
                "render": "read-both/v1",
                "sources": [
                    {"role": "methodology", "path": METHOD},
                    {"role": "host-context", "path": CONTEXT}
                ],
                "outputs": [
                    {"role": "agents-entrypoint", "path": "AGENTS.md"},
                    {"role": "claude-entrypoint", "path": "CLAUDE.md"}
                ]
            }))
            .unwrap(),
        );
        for name in ["AGENTS.md", "CLAUDE.md"] {
            host.write(
                name,
                format!("host preface\n{BEGIN}\nold reading route\n{END}\nhost tail"),
            );
        }
        let before = host.snapshot();
        let result = dispatch(&[
            if init_command {
                "init".into()
            } else {
                "generate".into()
            },
            "--host-root".into(),
            host.root.clone().into_os_string(),
        ]);
        assert_eq!(result.exit_code, 1, "{result:?}");
        assert!(result.stderr.contains(MANIFEST), "{result:?}");
        assert_eq!(host.snapshot(), before);
    }
}

#[cfg(unix)]
#[test]
fn existing_alias_inode_survives_edits_and_repeated_init() {
    use std::os::unix::fs::MetadataExt;
    let host = Host::new();
    host.init().unwrap();
    let identity = || {
        let m = fs::symlink_metadata(host.root.join("AGENTS.md")).unwrap();
        (m.dev(), m.ino(), m.modified().unwrap())
    };
    let before = identity();
    assert!(generate(&host.root).unwrap().is_empty());
    host.write(METHOD, "changed method");
    assert_eq!(generate(&host.root).unwrap().len(), 1);
    assert_eq!(cli_init(&host, None, None).exit_code, 0);
    assert_eq!(identity(), before);
    assert_alias(&host);
}

#[test]
fn failure_after_fresh_alias_publication_removes_all_new_material() {
    let host = Host::new();
    let failure = test_support::init_with_failure(&host.root, &host.method, &host.context, 5, None)
        .unwrap_err();
    assert!(failure.contains("injected publication failure"));
    assert!(failure.contains("AGENTS.md") && failure.contains("unrestored=[]"));
    assert!(host.snapshot().is_empty(), "{failure}");
    host.init().unwrap();
    assert_alias(&host);
}

#[test]
fn incomplete_fresh_alias_rollback_names_unrestored_link_and_allows_explicit_recovery() {
    let host = Host::new();
    let failure =
        test_support::init_with_failure(&host.root, &host.method, &host.context, 5, Some(4))
            .unwrap_err();
    let path = fs::canonicalize(&host.root).unwrap().join("AGENTS.md");
    assert!(
        failure.contains(&format!("unrestored=[{path:?}]")),
        "{failure}"
    );
    assert!(
        fs::symlink_metadata(&path)
            .unwrap()
            .file_type()
            .is_symlink()
    );
    assert!(!host.root.join("CLAUDE.md").exists());
    fs::remove_file(&path).unwrap();
    assert!(!path.exists());
    host.init().unwrap();
    assert_alias(&host);
}

#[path = "atomic.rs"]
#[cfg(not(verus_keep_ghost))]
mod atomic;

#[test]
fn a_busy_checkout_leaves_an_independent_host_available() {
    let host = Host::new();
    let peer = Host::new();
    let guard = fs::File::open(&host.root).unwrap();
    guard.lock().unwrap();
    assert!(host.init().unwrap_err().contains("operation busy"));
    peer.init().unwrap();
    guard.unlock().unwrap();
    host.init().unwrap();
    assert_alias(&host);
}

#[test]
fn a_replaced_backup_is_not_reported_as_the_recovery_copy() {
    use std::os::unix::fs::MetadataExt;
    thread_local! {
        static ROOT: std::cell::RefCell<Option<PathBuf>> = const { std::cell::RefCell::new(None) };
    }
    fn change(point: &str) {
        if point == "published-5" {
            let root = ROOT.with_borrow_mut(|slot| slot.take().unwrap());
            let stage = staging_path(&root);
            let backup = stage.join("original-3");
            fs::rename(&backup, stage.join("moved")).unwrap();
            fs::copy(stage.join("moved"), &backup).unwrap();
            fs::write(root.join("CLAUDE.md"), b"new owner").unwrap();
        }
    }
    let host = Host::new();
    host.write("CLAUDE.md", "original");
    let root = host.root.canonicalize().unwrap();
    ROOT.with_borrow_mut(|slot| *slot = Some(root.clone()));
    let error =
        test_support::init_with_checkpoint(&root, &host.method, &host.context, change).unwrap_err();
    let stage = staging_path(&root);
    assert_eq!(host.read("CLAUDE.md"), b"new owner");
    assert_eq!(fs::read(stage.join("original-3")).unwrap(), b"original");
    assert_eq!(fs::read(stage.join("moved")).unwrap(), b"original");
    assert_ne!(
        fs::metadata(stage.join("moved")).unwrap().ino(),
        fs::metadata(stage.join("original-3")).unwrap().ino()
    );
    assert!(
        error.ends_with(&format!("original staging retained at {}", stage.display())),
        "{error}"
    );
    assert!(!error.contains("original retained at "), "{error}");
}

#[test]
fn cleanup_does_not_remove_an_independent_directory_at_the_staging_path() {
    thread_local! {
        static ROOT: std::cell::RefCell<Option<PathBuf>> = const { std::cell::RefCell::new(None) };
    }
    fn swap(point: &str) {
        if point == "published-5" {
            let root = ROOT.with_borrow_mut(|slot| slot.take().unwrap());
            let stage = staging_path(&root);
            fs::rename(&stage, root.parent().unwrap().join("saved-stage")).unwrap();
            fs::create_dir(&stage).unwrap();
            fs::write(stage.join("independent"), b"not ours").unwrap();
            if root
                .parent()
                .unwrap()
                .join("saved-stage/original-3")
                .is_file()
            {
                fs::write(root.join("CLAUDE.md"), b"new owner").unwrap();
            }
            ROOT.with_borrow_mut(|slot| *slot = Some(stage));
        }
    }
    let host = Host::new();
    let root = host.root.canonicalize().unwrap();
    ROOT.with_borrow_mut(|slot| *slot = Some(root.clone()));
    let result = test_support::init_with_checkpoint(&root, &host.method, &host.context, swap);
    let path = ROOT.with_borrow_mut(|slot| slot.take().unwrap());
    assert!(root.join(MANIFEST).is_file());
    assert_eq!(
        fs::read(path.join("independent")).ok().as_deref(),
        Some(&b"not ours"[..]),
        "replacement removed, publication result {result:?}"
    );
    let error = result.unwrap_err();
    assert!(
        error.starts_with("instructions published; temporary cleanup failed:"),
        "{error}"
    );
    assert!(error.contains(&path.display().to_string()), "{error}");

    // If settlement also fails, the old name no longer proves the recovery location.
    let host = Host::new();
    host.write("CLAUDE.md", "original");
    let root = host.root.canonicalize().unwrap();
    ROOT.with_borrow_mut(|slot| *slot = Some(root.clone()));
    let error =
        test_support::init_with_checkpoint(&root, &host.method, &host.context, swap).unwrap_err();
    let path = ROOT.with_borrow_mut(|slot| slot.take().unwrap());
    assert_eq!(host.read("CLAUDE.md"), b"new owner");
    assert_eq!(
        fs::read(root.parent().unwrap().join("saved-stage/original-3")).unwrap(),
        b"original"
    );
    assert_eq!(fs::read(path.join("independent")).unwrap(), b"not ours");
    assert!(
        error.contains("original staging location unknown:"),
        "{error}"
    );
    assert!(!error.contains("original staging retained at"), "{error}");
    assert!(!error.contains("original retained at"), "{error}");
}

#[cfg(not(verus_keep_ghost))]
fn staging_path(root: &Path) -> PathBuf {
    fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| {
            path.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with(".chrono-instructions-")
        })
        .unwrap()
}

/// Replace only the isolated fixture's staging path, leaving an ordinary
/// file that cannot be removed by remove_dir_all, even when running as root.
#[test]
fn cleanup_failure_after_publication_does_not_undo_the_outputs() {
    cleanup_failure_at("published-5");
}

#[test]
fn cleanup_failure_after_rollback_does_not_replace_the_first_error() {
    cleanup_failure_at("restored-dir-0");
}

#[test]
fn cleanup_failure_before_installation_preserves_the_preparation_error() {
    cleanup_failure_at("staged-dir-0");
}

#[cfg(not(verus_keep_ghost))]
fn cleanup_failure_at(when: &'static str) {
    thread_local! {
        static CASE: std::cell::RefCell<Option<(PathBuf, PathBuf, &'static str)>> = const { std::cell::RefCell::new(None) };
    }
    fn interfere(point: &str) {
        CASE.with_borrow_mut(|case| {
            let Some((root, method, when)) = case.as_ref() else {
                return;
            };
            if *when == "restored-dir-0" && point == "published-5" {
                fs::write(method, b"independent edit").unwrap();
            }
            if *when != point {
                return;
            }
            let stage = staging_path(root);
            fs::rename(&stage, root.parent().unwrap().join("saved-stage")).unwrap();
            fs::write(stage, b"independent replacement").unwrap();
            case.take();
        });
    }

    let host = Host::new();
    let root = host.root.canonicalize().unwrap();
    CASE.with_borrow_mut(|c| *c = Some((root.clone(), host.method.clone(), when)));
    let error = test_support::init_with_checkpoint(&root, &host.method, &host.context, interfere)
        .unwrap_err();
    assert!(CASE.with_borrow(Option::is_none), "{when}: {error}");
    let replacement = staging_path(&root);
    assert_eq!(fs::read(&replacement).unwrap(), b"independent replacement");
    if when == "published-5" {
        assert!(
            error.starts_with("instructions published; temporary cleanup failed:"),
            "{error}"
        );
        assert!(root.join(MANIFEST).is_file());
        assert_alias(&host);
    } else {
        assert!(!root.join(MANIFEST).exists());
        assert!(!root.join(".chrono-harness").exists());
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1);
        let (first, cleanup) = error
            .split_once("; temporary cleanup failed:")
            .unwrap_or_else(|| panic!("{when}: lost cleanup failure: {error}"));
        assert!(!cleanup.is_empty());
        if when == "restored-dir-0" {
            assert!(
                first.contains("external input changed after preparation; published="),
                "{error}"
            );
            assert!(first.ends_with("unrestored=[]"), "{error}");
            assert_eq!(fs::read(&host.method).unwrap(), b"independent edit");
        } else {
            assert!(
                first.starts_with(&replacement.join("dir-1").display().to_string()),
                "{error}"
            );
            assert!(!first.contains("published="));
        }
    }
}

#[test]
fn completed_generation_and_noop_leave_only_host_inputs_and_guides() {
    let host = Host::new();
    host.init().unwrap();
    assert!(!host.root.join(".chrono-harness/state").exists());
    assert!(!fs::read_dir(&host.root).unwrap().any(|e| {
        e.unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".chrono-instructions-")
    }));
    let before = host.snapshot();
    assert!(generate(&host.root).unwrap().is_empty());
    assert_eq!(host.snapshot(), before);
}

#[test]
fn live_rule_selection_follows_upstream_and_preserves_local_work() {
    let host = tempfile::tempdir().unwrap();
    let path = host.path().join(".chrono-harness/rules.json");
    fs::create_dir(path.parent().unwrap()).unwrap();
    fs::write(host.path().join("CLAUDE.md"), "Local additions.").unwrap();
    let fetch = |rules: &[(&str, &str)]| {
        serde_json::to_vec(&serde_json::json!({
            "schema": "chrono-agent-rules/v1", "notice": "Source",
            "rules": rules.iter().map(|(id,text)| serde_json::json!({"id":id,"text":text})).collect::<Vec<_>>()
        })).unwrap()
    };
    let old = [("first", "old")];
    let new = [("first", " edited\r\n正文  "), ("next", "added")];
    let load = |entries: &[(&str, &str)]| {
        chrono_instructions::test_support::read_rules(host.path(), || Ok(fetch(entries))).unwrap()
    };
    assert!(load(&old).contains("old"));
    let all = load(&new);
    assert_eq!(
        all,
        "Source\n\n## first\n\n edited\r\n正文  \n\n## next\n\nadded\n"
    );
    fs::write(&path, r#"{"mode":"all","exclude":["first"]}"#).unwrap();
    assert_eq!(load(&new), "Source\n\n## next\n\nadded\n");
    fs::write(&path, r#"{"mode":"only","include":["first"]}"#).unwrap();
    assert_eq!(load(&new), "Source\n\n## first\n\n edited\r\n正文  \n");
    fs::write(
        &path,
        r#"{"mode":"only","include":["missing","next","next"]}"#,
    )
    .unwrap();
    assert_eq!(load(&new), "Source\n\n## next\n\nadded\n");
    assert_eq!(load(&old), "");
    assert!(
        chrono_instructions::test_support::read_rules(host.path(), || Ok(fetch(&[
            ("first", "a"),
            ("first", "b"),
            ("next", "included")
        ])))
        .is_err()
    );
    for disabled in [r#"{"mode":"off"}"#, r#"{"mode":"only","include":[]}"#] {
        fs::write(&path, disabled).unwrap();
        assert_eq!(
            chrono_instructions::test_support::read_rules(host.path(), || panic!("network"))
                .unwrap(),
            ""
        );
    }
    fs::write(&path, r#"{"mode":"all","include":["first"]}"#).unwrap();
    assert!(
        chrono_instructions::test_support::read_rules(host.path(), || panic!("network")).is_err()
    );
    fs::remove_file(&path).unwrap();
    assert!(
        chrono_instructions::test_support::read_rules(host.path(), || Err("offline".into()))
            .is_err()
    );
    assert!(
        chrono_instructions::test_support::read_rules(host.path(), || Ok(fetch(&[
            ("first", "a"),
            ("first", "b")
        ])))
        .is_err()
    );
    assert_eq!(
        fs::read_to_string(host.path().join("CLAUDE.md")).unwrap(),
        "Local additions."
    );
}

#[test]
fn rules_trace_and_sync_use_the_selected_channel_and_only_successful_stdout() {
    use std::ffi::OsStr;
    use std::os::unix::{ffi::OsStrExt, process::ExitStatusExt};
    use std::process::{ExitStatus, Output};
    let host = Host::new();
    host.write("CLAUDE.md", "local\n");
    let before = host.snapshot();
    let root = host.root.as_os_str();
    let rules = [OsString::from("rules"), "--host-root".into(), root.into()];
    let mut trace = rules.to_vec();
    trace.push("--trace".into());
    let sync = [
        OsString::from("sync-rules"),
        "--host-root".into(),
        root.into(),
    ];
    let feed = br#"{"schema":"chrono-agent-rules/v1","notice":"note","rules":[{"id":"one","text":" body "}]}"#;
    for (locale, expected, name) in [
        (None, "zh-CN", "rules.json"),
        (Some(OsStr::new("zh-CN")), "zh-CN", "rules.json"),
        (Some(OsStr::new("en")), "en", "rules.en.json"),
    ] {
        let url = format!(
            "https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules/{name}"
        );
        for args in [rules.as_slice(), trace.as_slice(), sync.as_slice()] {
            for code in [-1, 9, 28, 0] {
                let unchanged = host.snapshot();
                let mut called = false;
                let result = test_support::dispatch_in(args, locale, |command| {
                    called = true;
                    assert_eq!(command.get_program(), "curl");
                    assert_eq!(
                        command.get_args().collect::<Vec<_>>(),
                        [
                            "-q",
                            "--fail",
                            "--silent",
                            "--show-error",
                            "--location",
                            "--proto",
                            "=https",
                            "--proto-redir",
                            "=https",
                            "--max-time",
                            "30",
                            "--max-filesize",
                            "4194304",
                            url.as_str()
                        ]
                    );
                    if code == -1 {
                        return Err(std::io::Error::other("spawn failed"));
                    }
                    Ok(Output {
                        status: ExitStatus::from_raw(code << 8),
                        stdout: feed.to_vec(),
                        stderr: b"  upstream error\n".to_vec(),
                    })
                });
                assert!(called);
                if args != sync || code != 0 {
                    assert_eq!(host.snapshot(), unchanged);
                }
                if code != 0 {
                    assert_eq!(result.exit_code, 1);
                    assert!(result.stdout.is_empty());
                    let expected_error = if code == -1 {
                        "fetch upstream rules: spawn failed".to_string()
                    } else {
                        format!("fetch upstream rules (exit status: {code}): upstream error")
                    };
                    assert!(
                        result.stderr.ends_with(&format!("{expected_error}\n")),
                        "{}",
                        result.stderr
                    );
                } else {
                    assert_eq!(result.exit_code, 0, "{}", result.stderr);
                    assert!(result.stderr.is_empty());
                    if args == rules {
                        assert_eq!(result.stdout, "note\n\n## one\n\n body \n");
                    } else if args == trace {
                        let value: serde_json::Value =
                            serde_json::from_str(&result.stdout).unwrap();
                        assert_eq!(value["source"]["locale"], expected);
                        assert_eq!(value["source"]["url"], url);
                        assert_eq!(value["use"], "unknown");
                    } else {
                        assert!(result.stdout.is_empty());
                        let guide = fs::read_to_string(host.root.join("CLAUDE.md")).unwrap();
                        assert!(guide.contains("note\n\n## one\n\n body \n"));
                    }
                }
            }
        }
    }
    let installed = host.snapshot();
    assert_ne!(installed, before);
    for bad in [OsStr::new("fr"), OsStr::from_bytes(&[255])] {
        for args in [rules.as_slice(), trace.as_slice(), sync.as_slice()] {
            let result =
                test_support::dispatch_in(args, Some(bad), |_| panic!("invalid locale requested"));
            assert_eq!(result.exit_code, 1);
            assert!(
                result
                    .stderr
                    .contains("CHRONO_INSTRUCTIONS_LOCALE must be en or zh-CN")
            );
            assert_eq!(host.snapshot(), installed);
        }
    }
    host.write(".chrono-harness/rules.json", r#"{"mode":"off"}"#);
    let off =
        test_support::dispatch_in(&rules, Some(OsStr::new("fr")), |_| panic!("disabled feed"));
    assert_eq!(off.exit_code, 0);
    assert!(off.stdout.is_empty());
}

#[test]
fn an_invalid_excluded_row_stops_read_trace_and_sync_at_the_first_error() {
    use test_support::{read_rules, sync_rules, trace_rules};
    let host = Host::new();
    host.write(
        ".chrono-harness/rules.json",
        r#"{"mode":"only","include":["keep"]}"#,
    );
    host.write("CLAUDE.md", b"host\n");
    let before = host.snapshot();
    for (schema, first, second, error) in [
        (
            "unsupported",
            "skip",
            "again",
            "unsupported rules schema: unsupported",
        ),
        (
            "chrono-agent-rules/v1",
            "skip",
            "again",
            "empty or duplicate upstream rule: skip",
        ),
        (
            "chrono-agent-rules/v1",
            "different",
            "\u{2003}\r\n",
            "empty or duplicate upstream rule: different",
        ),
        (
            "chrono-agent-rules/v1",
            "",
            "new",
            "empty or duplicate upstream rule: ",
        ),
    ] {
        let load = || {
            Ok(serde_json::to_vec(&serde_json::json!({
                "schema":schema, "notice":"notice",
                "rules":[{"id":"skip","text":"first"}, {"id":"keep","text":"selected"},
                    {"id":first,"text":second}, {"id":"later","text":"  "}]
            }))
            .unwrap())
        };
        assert_eq!(read_rules(&host.root, load).unwrap_err(), error);
        assert_eq!(trace_rules(&host.root, load).unwrap_err(), error);
        assert_eq!(sync_rules(&host.root, load).unwrap_err(), error);
        assert_eq!(host.snapshot(), before);
    }
}

#[test]
fn embedded_trace_binds_the_installed_catalog_without_rewriting_the_guide() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    let host = TempDir::new().unwrap();
    let selection = host.path().join(".chrono-harness/rules.json");
    fs::create_dir(selection.parent().unwrap()).unwrap();
    let policy = json!({"mode":"only","include":["cost.measure","cost.measure"]});
    fs::write(&selection, policy.to_string()).unwrap();
    let trace = || -> Value {
        let result = dispatch(&[
            "rules".into(),
            "--host-root".into(),
            host.path().into(),
            "--trace".into(),
            "--embedded".into(),
        ]);
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        serde_json::from_str(&result.stdout).unwrap()
    };
    let missing = trace();
    assert_eq!(missing["guide"]["state"], "missing");
    let locale = std::env::var("CHRONO_INSTRUCTIONS_LOCALE").unwrap_or_else(|_| "zh-CN".into());
    let url = if locale == "en" {
        "embedded:rules.en.json"
    } else {
        "embedded:rules.json"
    };
    let feed = dispatch(&[
        "publish-rules".into(),
        "--locale".into(),
        locale.clone().into(),
    ]);
    assert_eq!(feed.exit_code, 0);
    let bytes = feed.stdout.into_bytes();
    let digest = |data: &[u8]| {
        Sha256::digest(data)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    };
    assert_eq!(
        missing["source"],
        json!({"url":url,"locale":locale,"sha256":digest(&bytes)})
    );
    test_support::sync_rules(host.path(), || Ok(bytes.clone())).unwrap();
    let current = trace();
    assert_eq!(current["guide"]["state"], "current");
    assert_eq!(current["guide"]["agents_alias"], true);
    assert_eq!(current["use"], "unknown");
    let selected: Vec<_> = current["rules"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|rule| rule["selected"] == true)
        .collect();
    assert_eq!(selected.len(), 1);
    assert_eq!(selected[0]["id"], "cost.measure");
    let mut changed: Value = serde_json::from_slice(&bytes).unwrap();
    let rule = changed["rules"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|rule| rule["id"] == "cost.measure")
        .unwrap();
    assert_eq!(
        selected[0]["sha256"],
        digest(rule["text"].as_str().unwrap().as_bytes())
    );
    rule["text"] = json!("Different rule version");
    test_support::sync_rules(host.path(), || Ok(serde_json::to_vec(&changed).unwrap())).unwrap();
    let path = host.path().join("CLAUDE.md");
    let installed = fs::read(&path).unwrap();
    assert_eq!(trace()["guide"]["state"], "stale");
    fs::write(&selection, r#"{"mode":"off"}"#).unwrap();
    let off = trace();
    assert_eq!(off["guide"]["state"], "stale");
    assert_eq!(off["source"], Value::Null);
    assert_eq!(off["rules"], json!([]));
    assert_eq!(fs::read(path).unwrap(), installed);
}

#[test]
fn rule_trace_distinguishes_selection_projection_and_actual_use() {
    use chrono_instructions::test_support::{sync_rules, trace_rules};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    let first = tempfile::tempdir().unwrap();
    let second = tempfile::tempdir().unwrap();
    let guide = first.path().join("CLAUDE.md");
    let selection = first.path().join(".chrono-harness/rules.json");
    fs::create_dir(selection.parent().unwrap()).unwrap();
    fs::write(&selection, r#"{"mode":"all","exclude":["ignored"]}"#).unwrap();
    let addition = "Local reference to ignored.\n";
    fs::write(&guide, addition).unwrap();
    let feed = |text: &str| {
        serde_json::to_vec(&json!({"schema":"chrono-agent-rules/v1","notice":"source",
            "rules":[{"id":"same","text":text},{"id":"ignored","text":"other"}]}))
        .unwrap()
    };
    let observe = |root: &std::path::Path, text: &str| -> Value {
        serde_json::from_str(&trace_rules(root, || Ok(feed(text))).unwrap()).unwrap()
    };
    assert_eq!(observe(first.path(), "v1")["guide"]["state"], "missing");
    sync_rules(first.path(), || Ok(feed("v1"))).unwrap();
    let installed = fs::read(&guide).unwrap();
    let v1 = observe(first.path(), "v1");
    assert_eq!(v1["rules"][0]["id"], "same");
    assert_eq!(v1["rules"][0]["selected"], true);
    assert_eq!(v1["rules"][1]["selected"], false);
    assert_eq!(
        v1["source"]["sha256"],
        Sha256::digest(feed("v1"))
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    );
    assert_eq!(v1["guide"]["state"], "current");
    assert_eq!(v1["guide"]["host_ranges"][0], json!([0, addition.len()]));
    assert_eq!(
        v1["guide"]["sha256"],
        Sha256::digest(&installed)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    );
    assert_eq!(v1["use"], "unknown");
    let v2 = observe(first.path(), "新版");
    assert_ne!(v1["rules"][0]["sha256"], v2["rules"][0]["sha256"]);
    assert_eq!(v2["guide"]["state"], "stale");
    assert_eq!(v2["use"], "unknown");
    assert_eq!(observe(second.path(), "v1")["rules"][1]["selected"], true);
    fs::write(&selection, r#"{"mode":"off"}"#).unwrap();
    let off: Value =
        serde_json::from_str(&trace_rules(first.path(), || panic!("offline")).unwrap()).unwrap();
    assert_eq!(off["source"], Value::Null);
    assert_eq!(off["guide"]["state"], "stale");
    assert_eq!(fs::read(&guide).unwrap(), installed);
}

#[test]
fn trace_and_sync_share_the_exact_old_span_and_host_bytes() {
    use serde_json::{Value, json};
    use test_support::{sync_rules, trace_rules};
    let host = Host::new();
    host.write(".chrono-harness/rules.json", r#"{"mode":"off"}"#);
    let offline = || panic!("disabled subscriptions must not fetch");
    let trace = || -> Value {
        let before = host.snapshot();
        let trace = trace_rules(&host.root, offline).unwrap();
        assert_eq!(host.snapshot(), before);
        serde_json::from_str(&trace).unwrap()
    };
    let block = format!("{BEGIN}\n{END}");
    let stale = format!("{BEGIN}\r\nold\r\n{END}");
    let prefix = b"\xffhost\r\n";
    let suffix = b"\r\n\x80local";
    host.write(
        "CLAUDE.md",
        [prefix.as_slice(), stale.as_bytes(), suffix].concat(),
    );
    let old = trace();
    assert_eq!(old["guide"]["state"], "stale");
    let end = prefix.len() + stale.len();
    assert_eq!(
        old["guide"]["host_ranges"],
        json!([[0, prefix.len()], [end, end + suffix.len()]])
    );
    sync_rules(&host.root, offline).unwrap();
    assert_alias(&host);
    assert_eq!(
        host.read("CLAUDE.md"),
        [prefix.as_slice(), block.as_bytes(), suffix].concat()
    );
    let new = trace();
    let end = prefix.len() + block.len();
    assert_eq!(new["guide"]["state"], "current");
    assert_eq!(
        new["guide"]["host_ranges"],
        json!([[0, prefix.len()], [end, end + suffix.len()]])
    );
    host.write("CLAUDE.md", &block);
    assert_eq!(trace()["guide"]["host_ranges"], json!([]));
    host.write("CLAUDE.md", prefix);
    assert_eq!(trace()["guide"]["host_ranges"], json!([[0, prefix.len()]]));
}

#[test]
fn a_regular_agents_donor_supplies_bytes_and_mode_but_is_not_an_installed_guide() {
    use std::os::unix::fs::PermissionsExt;
    use test_support::{sync_rules, trace_rules};
    let host = Host::new();
    host.write(".chrono-harness/rules.json", r#"{"mode":"off"}"#);
    let offline = || panic!("disabled subscriptions must not fetch");
    let block = format!("{BEGIN}\n{END}");
    host.write("AGENTS.md", format!("note\n{block}"));
    fs::set_permissions(
        host.root.join("AGENTS.md"),
        fs::Permissions::from_mode(0o640),
    )
    .unwrap();
    let before = host.snapshot();
    let trace: serde_json::Value =
        serde_json::from_str(&trace_rules(&host.root, offline).unwrap()).unwrap();
    assert_eq!(trace["guide"]["state"], "missing");
    assert_eq!(trace["guide"]["host_ranges"], serde_json::json!([]));
    assert_eq!(trace["guide"]["sha256"], serde_json::Value::Null);
    assert_eq!(host.snapshot(), before);
    sync_rules(&host.root, offline).unwrap();
    assert_alias(&host);
    assert_eq!(host.read("CLAUDE.md"), format!("note\n{block}").as_bytes());
    let mode = || {
        fs::metadata(host.root.join("CLAUDE.md"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777
    };
    assert_eq!(mode(), 0o640);
    fs::remove_file(host.root.join("AGENTS.md")).unwrap();
    host.write("AGENTS.md", format!("note\n{BEGIN}\nold\n{END}"));
    fs::set_permissions(
        host.root.join("AGENTS.md"),
        fs::Permissions::from_mode(0o600),
    )
    .unwrap();
    sync_rules(&host.root, offline).unwrap();
    assert_eq!(mode(), 0o640);
    assert_alias(&host);
    assert!(sync_rules(&host.root, offline).unwrap().is_empty());
}

#[test]
fn root_guides_follow_published_selection_without_losing_host_text() {
    use chrono_instructions::test_support::sync_rules;
    let h = tempfile::tempdir().unwrap();
    let guide = h.path().join("CLAUDE.md");
    let alias = h.path().join("AGENTS.md");
    fs::write(&guide, "local build command\n").unwrap();
    let selection = h.path().join(".chrono-harness/rules.json");
    let feed = |label: &str| {
        serde_json::to_vec(&serde_json::json!({
            "schema":"chrono-agent-rules/v1","notice":"attribution",
            "rules":[{"id":"first","text":label},{"id":"second","text":"second body"}]
        }))
        .unwrap()
    };
    sync_rules(h.path(), || Ok(feed("old"))).unwrap();
    assert_eq!(
        fs::read_link(&alias).unwrap(),
        std::path::Path::new("CLAUDE.md")
    );
    let initial = fs::read_to_string(&alias).unwrap();
    assert!(initial.contains("second body") && initial.contains("old"));
    assert!(sync_rules(h.path(), || Ok(feed("old"))).unwrap().is_empty());
    fs::create_dir(selection.parent().unwrap()).unwrap();
    fs::write(&selection, r#"{"mode":"only","include":["first"]}"#).unwrap();
    sync_rules(h.path(), || Ok(feed("new"))).unwrap();
    let updated = fs::read_to_string(&guide).unwrap();
    assert!(updated.starts_with("local build command\n") && updated.contains("new"));
    assert!(!updated.contains("old") && !updated.contains("second body"));
    assert!(sync_rules(h.path(), || Err("offline".into())).is_err());
    assert_eq!(fs::read_to_string(&guide).unwrap(), updated);
    assert!(sync_rules(h.path(), || Ok(feed("<!-- chrono-instructions"))).is_err());
    assert_eq!(fs::read_to_string(&guide).unwrap(), updated);
    assert_eq!(
        fs::read_link(&alias).unwrap(),
        std::path::Path::new("CLAUDE.md")
    );
    fs::write(&selection, r#"{"mode":"off"}"#).unwrap();
    sync_rules(h.path(), || panic!("unexpected network access")).unwrap();
    let off = fs::read_to_string(alias).unwrap();
    assert!(off.starts_with("local build command\n") && !off.contains("## first"));
}

#[test]
fn sync_rechecks_selection_and_manifest_after_fetch_even_for_unchanged_guides() {
    use test_support::sync_rules;
    const CONFIG: &str = ".chrono-harness/rules.json";
    const ABSENT: &str = "unchanged destination or literal alias changed";
    let feed = |body| {
        serde_json::to_vec(&serde_json::json!({
            "schema":"chrono-agent-rules/v1","notice":"notice",
            "rules":[{"id":"rule","text":body}]
        }))
        .unwrap()
    };
    for (existing, path, message) in [
        (false, CONFIG, ABSENT),
        (true, CONFIG, "registered input changed during preparation"),
        (false, MANIFEST, ABSENT),
        (true, MANIFEST, ABSENT),
    ] {
        for body in ["old", "new"] {
            let host = Host::new();
            if existing {
                host.write(CONFIG, r#"{"mode":"all"}"#);
            }
            host.write("CLAUDE.md", "local rules\n");
            sync_rules(&host.root, || Ok(feed("old"))).unwrap();
            let before = host.read("CLAUDE.md");
            let edit = if path == CONFIG {
                r#"{"mode":"off"}"#
            } else {
                "{}"
            };
            let error = sync_rules(&host.root, || {
                host.write(path, edit);
                Ok(feed(body))
            })
            .unwrap_err();
            let absolute = host.root.canonicalize().unwrap().join(path);
            let mut expected = format!("{}: {message}", absolute.display());
            if message == ABSENT && body == "new" {
                expected.push_str("; published=[]; unrestored=[]");
            }
            assert_eq!(error, expected);
            assert_eq!(host.read(path), edit.as_bytes());
            assert_eq!(host.read("CLAUDE.md"), before);
            assert_alias(&host);
        }
    }
}

#[test]
fn local_manifest_precedes_invalid_selection_and_only_missing_rules_default() {
    use test_support::{read_rules, sync_rules, trace_rules};
    let host = Host::new();
    let no_fetch = || panic!("unexpected fetch");
    let bad_root = format!("host root is not a directory: {}", host.method.display());
    assert_eq!(read_rules(&host.method, no_fetch).unwrap_err(), bad_root);
    assert_eq!(trace_rules(&host.method, no_fetch).unwrap_err(), bad_root);
    let config = host.root.join(".chrono-harness/rules.json");
    fs::create_dir_all(&config).unwrap();
    let error = read_rules(&host.root, no_fetch).unwrap_err();
    assert!(error.starts_with(&format!("{}: ", config.display())));
    let error = sync_rules(&host.root, no_fetch).unwrap_err();
    assert!(
        error.ends_with("rules.json: expected a regular file (aliases are not supported here)")
    );
    host.write(MANIFEST, "{}");
    let local = "host uses a local instruction manifest; use generate";
    assert_eq!(sync_rules(&host.root, no_fetch).unwrap_err(), local);
    assert_eq!(trace_rules(&host.root, no_fetch).unwrap_err(), local);
    assert!(!host.root.join("CLAUDE.md").exists());
}

#[test]
fn guide_and_feed_share_the_exact_resolved_projection() {
    use chrono_instructions::test_support::{publish_catalog, read_rules, sync_rules};
    use serde_json::{Value, json};
    const CATALOG: &str = ".chrono-harness/instructions/catalog.json";
    let host = Host::new();
    host.init().unwrap();
    let mut catalog: Value = serde_json::from_slice(&host.read(CATALOG)).unwrap();
    let make_atom = |id, requires, text| json!({"id":id,"requires":requires,"variants":[{"locale":"en","source":{"type":"inline","text":text}}]});
    catalog["atoms"] = json!([
        make_atom("base", &[][..], "base\r\n"),
        make_atom("left", &["base"][..], "left"),
        make_atom("right", &["base"][..], "right"),
        make_atom("top", &["left", "empty", "right", "left"][..], "top"),
        make_atom("empty", &["base"][..], "")
    ]);
    catalog["layouts"] = json!([{"id":"guide","sections":[
        {"depth":1,"titles":[{"locale":"en","text":"Methods"}],"atoms":[]},
        {"depth":2,"titles":[{"locale":"en","text":"Decide"}],"atoms":["top","right"]},
        {"depth":2,"titles":[{"locale":"en","text":"Inspect"}],"atoms":["base","left"]}
    ]}]);
    let mut manifest: Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    manifest["outputs"] = json!([
        {"id":"root","path":"CLAUDE.md","format":"root-guide","locale":"en","roots":["top"]}
    ]);
    manifest["outputs"][0]["roots"] = json!(["top", "left", "top"]);
    let publish = |catalog: &Value, manifest: &Value| {
        publish_catalog(
            &serde_json::to_vec(catalog).unwrap(),
            &serde_json::to_vec(manifest).unwrap(),
        )
    };
    for (layout, expected) in [
        (
            None,
            vec![
                ("base", "base\r\n"),
                ("left", "left"),
                ("right", "right"),
                ("top", "top"),
            ],
        ),
        (
            Some("guide"),
            vec![
                ("top", "top"),
                ("right", "right"),
                ("base", "base\r\n"),
                ("left", "left"),
            ],
        ),
    ] {
        manifest["outputs"][0]["layout"] = json!(layout);
        host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
        host.write(CATALOG, serde_json::to_vec(&catalog).unwrap());
        generate(&host.root).unwrap();
        assert_alias(&host);
        let document = String::from_utf8(host.read("CLAUDE.md")).unwrap();
        let feed = publish(&catalog, &manifest).unwrap();
        let parsed: Value = serde_json::from_str(&feed).unwrap();
        let expected_rows: Vec<_> = expected
            .iter()
            .map(|(id, text)| json!({"id": id, "text": text}))
            .collect();
        assert_eq!(parsed["rules"], json!(expected_rows));
        let notice = parsed["notice"].as_str().unwrap();
        let mut expected_sync = format!("{notice}\n");
        for (id, text) in expected {
            expected_sync.push_str(&format!("\n## {id}\n\n{text}\n"));
        }
        let subscriber = Host::new();
        subscriber.write("CLAUDE.md", b"Local text.\n");
        let projection = read_rules(&subscriber.root, || Ok(feed.as_bytes().to_vec())).unwrap();
        assert_eq!(projection, expected_sync);
        let fetch = || Ok(feed.as_bytes().to_vec());
        sync_rules(&subscriber.root, fetch).unwrap();
        assert_alias(&subscriber);
        assert_eq!(
            String::from_utf8(subscriber.read("CLAUDE.md")).unwrap(),
            format!("Local text.\n{BEGIN}\n{expected_sync}{END}\n"),
        );
        assert!(sync_rules(&subscriber.root, fetch).unwrap().is_empty());
        let expected_document = if layout.is_some() {
            "# Methods\n\n## Decide\n\ntop\n\nright\n\n## Inspect\n\nbase\r\n\n\nleft"
        } else {
            "base\r\n\n\nleft\n\nright\n\ntop"
        };
        assert!(document.contains(expected_document), "{document}");
    }

    manifest["outputs"][0]["layout"] = json!("absent");
    assert_eq!(
        publish(&catalog, &manifest).unwrap_err(),
        "output root: unknown layout absent"
    );
    manifest["outputs"][0]["layout"] = json!(null);
    catalog["atoms"][4]["variants"][0]["source"]["text"] = json!(" \r\n ");
    assert_eq!(
        publish(&catalog, &manifest).unwrap_err(),
        "empty or duplicate upstream rule: empty"
    );
    catalog["atoms"][1]["variants"][0]["source"]["text"] = json!("\u{2003}");
    assert_eq!(
        publish(&catalog, &manifest).unwrap_err(),
        "empty or duplicate upstream rule: left"
    );
}

#[test]
fn a_deep_catalog_uses_the_same_order_on_a_small_thread_stack() {
    use serde_json::{Value, json};
    const CATALOG: &str = ".chrono-harness/instructions/catalog.json";
    let host = Host::new();
    host.init().unwrap();
    let mut manifest: Value = serde_json::from_slice(&host.read(MANIFEST)).unwrap();
    manifest["outputs"] = json!([
        {"id":"root","path":"CLAUDE.md","format":"root-guide","locale":"en","roots":["r0"]}
    ]);
    host.write(MANIFEST, serde_json::to_vec(&manifest).unwrap());
    let mut catalog: Value = serde_json::from_slice(&host.read(CATALOG)).unwrap();
    catalog.as_object_mut().unwrap().remove("layouts");
    let mut atoms = Vec::new();
    for i in 0..4096 {
        let id = format!("r{i}");
        let child = format!("r{}", i + 1);
        let requires = [child.as_str()];
        let requires = if i == 4095 { &[] } else { requires.as_slice() };
        atoms.push(json!({"id":id,"requires":requires,
            "variants":[{"locale":"en","source":{"type":"inline","text":id}}]}));
    }
    catalog["atoms"] = json!(atoms);
    host.write(CATALOG, serde_json::to_vec(&catalog).unwrap());
    let root = host.root.clone();
    let published = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || generate(&root))
        .unwrap()
        .join()
        .unwrap()
        .unwrap();
    assert_eq!(published.len(), 1);
    let guide = String::from_utf8(host.read("CLAUDE.md")).unwrap();
    let expected = (0..4096)
        .rev()
        .map(|i| format!("r{i}"))
        .collect::<Vec<_>>()
        .join("\n\n");
    assert!(guide.contains(&expected));
}

#[test]
fn english_and_chinese_publications_select_the_same_root_rules() {
    let publish = |args: &[&str]| {
        let result = chrono_instructions::dispatch(
            &args
                .iter()
                .map(std::ffi::OsString::from)
                .collect::<Vec<_>>(),
        );
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        serde_json::from_str::<serde_json::Value>(&result.stdout).unwrap()
    };
    let chinese = publish(&["publish-rules"]);
    assert_eq!(chinese, publish(&["publish-rules", "--locale", "zh-CN"]));
    let english = publish(&["publish-rules", "--locale", "en"]);
    assert_ne!(chinese["notice"], english["notice"]);
    for feed in [&chinese, &english] {
        let host = Host::new();
        let load = || {
            test_support::read_rules(&host.root, || Ok(serde_json::to_vec(feed).unwrap())).unwrap()
        };
        let all = load();
        let selection = ".chrono-harness/rules.json";
        for id in [
            "dependency.upgrade",
            "candidate.cross-repository",
            "action.autonomy",
            "method.development-languages",
            "test.same-language",
            "goal.deliverable",
            "registry.explicit",
            "cost.measure",
            "recovery.bounded",
        ] {
            let heading = format!("## {id}\n");
            let only = serde_json::json!({"mode":"only","include":[id]});
            host.write(selection, only.to_string().as_bytes());
            let selected = load();
            assert!(selected.contains(&heading));
            assert_eq!(selected.matches("## ").count(), 1);
            let except = serde_json::json!({"mode":"all","exclude":[id]});
            host.write(selection, except.to_string().as_bytes());
            assert_eq!(all.matches(&heading).count(), 1);
            assert!(!load().contains(&heading));
        }
    }
    let rows = |feed: &serde_json::Value| feed["rules"].as_array().unwrap().clone();
    let (zh, en) = (rows(&chinese), rows(&english));
    assert_eq!(zh.len(), en.len());
    assert!(!en.is_empty());
    for (a, b) in zh.iter().zip(en) {
        assert_eq!(a["id"], b["id"]);
        assert_ne!(a["text"], b["text"], "{}", a["id"]);
    }
}

#[test]
fn startup_exit_reports_one_unhandled_error_without_a_business_status() {
    use std::io;
    use std::process::ExitCode;
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let reported = command_log::communicate(
        Vec::new(),
        &b""[..],
        || Ok(Some(2)),
        || panic!("business ran after startup failure"),
    );
    let exit = cli::deliver(reported, &mut stdout, &mut stderr);
    assert_eq!(exit, ExitCode::from(2));
    assert!(stdout.is_empty() && stderr.is_empty());

    let message = "cannot start\n\"配置\"";
    let failed = command_log::communicate(
        Vec::new(),
        &b""[..],
        || Err(io::Error::other(message)),
        || panic!("unlogged command"),
    );
    let exit = cli::deliver(failed, &mut stdout, &mut stderr);
    assert_eq!(exit, ExitCode::from(2));
    assert!(stdout.is_empty());
    assert_emergency(&stderr, "E_LOG_CONFIG", message, None);
}

#[cfg(not(verus_keep_ghost))]
fn assert_emergency(bytes: &[u8], code: &str, cause: &str, business: Option<u8>) {
    let line = bytes.strip_suffix(b"\n").expect("missing terminal newline");
    assert!(!line.contains(&b'\n'));
    let record: serde_json::Value = serde_json::from_slice(line).unwrap();
    assert_eq!(
        record,
        serde_json::json!({
            "schema": "chrono-log/v1",
            "event": "runtime.logging_failed",
            "producer": "chrono-instructions",
            "error": {"error": {
                "code": code, "message": cause, "context": {"operation_exit_code": business}
            }}
        })
    );
}

#[test]
fn delivery_keeps_the_business_status_and_appends_only_transport_errors() {
    use std::io;
    use std::process::ExitCode;
    let host = Host::new();
    let cause = "failed wait\nsecond line";
    for (args, business) in [
        (vec!["--version".into()], 0),
        (
            vec![
                "generate".into(),
                "--host-root".into(),
                host.root.as_os_str().to_owned(),
            ],
            1,
        ),
        (vec!["generate".into()], 2),
    ] {
        let expected = dispatch(&args);
        assert_eq!(expected.exit_code, business);
        for (joined, exit) in [(Some(business), business), (Some(2), 2), (None, 2)] {
            let mut stdout = Vec::new();
            let mut stderr = Vec::new();
            let result = command_log::communicate(
                Vec::new(),
                &b"{\"ready\":true}\n"[..],
                || {
                    joined
                        .map(|n| Some(i32::from(n)))
                        .ok_or_else(|| io::Error::other(cause))
                },
                || dispatch(&args),
            );
            assert_eq!(
                cli::deliver(result, &mut stdout, &mut stderr),
                ExitCode::from(exit)
            );
            assert_eq!(stdout, expected.stdout.as_bytes());
            let rest = stderr.strip_prefix(expected.stderr.as_bytes()).unwrap();
            if joined.is_none() {
                assert_emergency(rest, "E_LOG_WRITE", cause, Some(business));
            } else {
                assert!(rest.is_empty());
            }
        }
    }
}

#[test]
fn output_loss_beats_transport_failure_and_no_diagnostic_is_retried() {
    use std::io::{self, Write};
    use std::process::ExitCode;
    struct Closed(usize);
    impl Write for Closed {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            self.0 += 1;
            Err(io::ErrorKind::BrokenPipe.into())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let result = || {
        Ok((
            chrono_instructions::CliOutput {
                exit_code: 2,
                stdout: "output".into(),
                stderr: "problem\n".into(),
            },
            Err(io::Error::other("lost log")),
        ))
    };
    let mut out = Closed(0);
    let mut err = Closed(0);
    assert_eq!(
        cli::deliver(result(), &mut out, &mut err),
        ExitCode::from(1)
    );
    assert_eq!((out.0, err.0), (1, 0));
    let mut bytes = Vec::new();
    assert_eq!(
        cli::deliver(result(), &mut bytes, &mut err),
        ExitCode::from(1)
    );
    assert_eq!(bytes, b"output");
    assert_eq!(err.0, 1);
    let failed = Err(command_log::StartError::Transport(io::Error::other(
        "startup",
    )));
    assert_eq!(cli::deliver(failed, &mut out, &mut err), ExitCode::from(2));
    assert_eq!((out.0, err.0), (1, 2));
}

#[test]
fn rejected_options_never_start_a_partial_generation() {
    let host = Host::new();
    let before = host.snapshot();
    let root = host.root.to_str().unwrap();
    for words in [
        vec!["init", "--host-root", root, "--host-root", root],
        vec![
            "init",
            "--locale",
            "en",
            "--host-root",
            root,
            "--locale",
            "en",
        ],
        vec!["init", "--host-root", root, "--locale", ""],
        vec!["init", "--host-root", root, "--locale"],
        vec!["generate", "--host-root", root, "--locale", "en"],
        vec!["other", "--host-root", root],
    ] {
        let args = words.iter().map(OsString::from).collect::<Vec<_>>();
        let output = dispatch(&args);
        assert_eq!(output.exit_code, 2, "{words:?}");
        assert!(output.stderr.starts_with("E_USAGE:") && output.stdout.is_empty());
        assert_eq!(host.snapshot(), before);
    }
}
