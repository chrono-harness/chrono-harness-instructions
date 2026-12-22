# chrono-harness-instructions

[简体中文](README.zh-CN.md) · [Contributor setup](.chrono-harness/USAGE.md) · [GitHub conventions](docs/contributing.md) · [Product SPEC](spec/catalog.json)

Generate project guides from host-selected rules. **Use a subscription** to follow published rules by ID. **Use a local manifest** to maintain your own sources, layouts, Markdown and skills. Choose one owner for the managed block in a host.

## Try it in a new directory

Choose a [release](https://github.com/chrono-harness/chrono-harness-instructions/releases) and download the binary for your platform, `methodology-attribution.md`, `trureturing-Apache-2.0.txt` and `SHA256SUMS`. Verify SHA-256 against the manifest and install the executable as `chrono-instructions` on PATH outside your worktree. Keep the license and attribution with it. Replace the binary with another verified tag to upgrade or roll back. To build from source, run `cargo build --locked --manifest-path crates/instructions/Cargo.toml`.

Run this example from a Unix directory where `guide-demo` does not yet exist.

```sh
mkdir guide-demo
chrono-instructions init --host-root guide-demo --locale en
chrono-instructions generate --host-root guide-demo
```

Open `guide-demo/CLAUDE.md`. Its relative alias `AGENTS.md` leads to the same guide. The second command that writes guides should report zero changes. The count describes writes only. No judges run during generation.

## Maintain a local catalog

`init` registers sources in the host and generates guides. Edit `.chrono-harness/instructions/catalog.json` and `.chrono-harness/instructions/manifest.json` to choose references, output paths, locales and layouts. Run `chrono-instructions generate --host-root DIR` after edits. Keep long-lived sources and guides in host Git. Without an explicit language, a fresh root uses Simplified Chinese. `--methodology FILE` retains a single opaque file atom whose language defaults to `und`. `--host-context FILE` supplies host text. Use readable UTF-8 regular files. Omitted options on a registered host retain the original sources. Explicit conflicts fail before writing.

Give the generator exclusive access to the host. On failure it rolls back only objects still matching its own publication. It removes temporary directories after success or complete rollback. If independent edits prevent recovery, the error identifies the affected paths and worktree directory containing originals. Preserve those originals and compare with Git before resolving conflicts or retrying after interruption.

<a id="继承上游规则"></a>
## Subscribe to rules

Use a host without a local manifest. Set `CHRONO_INSTRUCTIONS_LOCALE = "en"` or `"zh-CN"` in mise's `[env]`. Without it, subscriptions retain the Chinese default. English is the default interface for help and messages. For a one-off selection, set the environment variable on that invocation.

From the host root, run `chrono-instructions rules --host-root .` to print selected IDs and text from the latest verified publication. Run `chrono-instructions sync-rules --host-root .` to update the managed block in `CLAUDE.md` and its relative alias `AGENTS.md`. Write host notes outside that block. Commit the guide so readers can work from a clone. Repeating a sync with the same inputs leaves the files alone. Fetches require HTTPS and curl. A fetch failure returns an error and preserves existing text.

Choose a policy in `.chrono-harness/rules.json`. With no selection file, all rules including future IDs apply.

| Selection | File content |
| --- | --- |
| All | `{"mode":"all"}` |
| All except named rules | `{"mode":"all","exclude":["job.wait"]}` |
| Only named rules | `{"mode":"only","include":["job.wait","artifact.cleanup"]}` |
| Disable the subscription | `{"mode":"off"}` |

IDs match in full. Revised text takes effect at the next read. Removed IDs cease to apply. Disabled and empty allowlists work offline. Browse the [English](https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules/rules.en.json) and [Chinese](https://raw.githubusercontent.com/chrono-harness/chrono-harness-instructions/published-rules/rules.json) feeds. `publish-rules --locale en` exports English from the embedded catalog. Changes to the catalog or default manifest publish automatically after successful checks on `dev`. Readers can fetch updated data without replacing their binaries or templates. A committed guide still requires synchronization.

For example, select `communication.plain-language` to explain a test result with verifiable evidence. Independently select `recovery.bounded` for timeouts, compiler errors, assertion failures, full disks and terminated processes. The [recovery model](docs/recovery-model.md) demonstrates safe replay and a counterexample to blind retry.

### Check which rules reached a host

```sh
chrono-instructions rules --host-root . --trace
chrono-instructions rules --host-root . --trace --embedded
```

Both commands are read-only. Pin the host commit before comparing results. `selection` records policy and input digest. `source` records locale, URL and SHA-256 of the raw feed. Disabled or empty selections skip the network and have a null source. Each `rules` row records ID, body SHA-256 and selection. The offline form uses a fixed binary's catalog. Its `embedded:rules.json` or `embedded:rules.en.json` digest matches that binary's corresponding publication. Live publication may have advanced.

`guide` identifies the canonical file digest, alias status and host-owned byte ranges `[start,end)`. An exact block is `current`, a different block is `stale`, and an absent file or block is `missing`. Count only selected rules with a current block, once per catalog digest, locale, ID and body digest. The alias adds no copy. Successful queries exit 0, read or validation failures exit 1. Actual `use` stays `unknown` until the executor provides the guide digest, rule IDs and actions taken.

## Diagnose a failed command

| Code | What to check |
| --- | --- |
| `E_USAGE` | Read `--help`. Check argument order, option values, repetition and required host paths. |
| `E_GENERATION` | Check registration, source paths, UTF-8, links, markers and conflicting edits. Preserve any rollback originals. |
| `E_RULES` | Check selection JSON, locale, network access and feed validity. Use `generate` on a host with a local manifest. |
| `E_GITHUB_EVENT` | Check the original input, event structure, machine alias and applicable trust bindings. Keep an unverified identity unknown. |
| `E_LOG_CONFIG`, `E_LOG_WRITE` | Inspect diagnostics setup, storage and the reported operation status before repeating a write. |

Configuration or transport failures in logging and usage errors exit 2. Command or output failures exit 1. Preserve the underlying diagnostic. Optional file logging requires `chrono-diagnostics`. Set directory, size, rotation count and optional retention in `.chrono-harness/logging.json`. Filter the selected directory's `runtime.jsonl` for `producer=chrono-instructions`. The tool uses `cli-events-v1`. Move older records from the `chrono-instructions/` subdirectory to host storage before upgrade if needed. Without file logging the binary runs independently.

<a id="github-工作事件"></a>
## GitHub work events

<a id="验证受保护的-agent"></a>
### Verify a protected agent

The receiver registers a stable `principal` with one dedicated OpenSSH Ed25519 public key per `(principal, machine)`. Retain the binding across accounts or bots. Register a separate binding on a new machine. Distinguish verified sessions by `(principal, machine, session)` and link related work by `task`. The signer reports runtime path, model, parent and outcome. Verify the parent's signed record separately when delegation requires authorization.

**Register a key.** The publisher uses a dedicated unencrypted OpenSSH Ed25519 private key readable only by the responsible account. Verify the fingerprint over an existing trusted channel. Generate a binding like this in receiver-controlled configuration.

```sh
jq -n --rawfile pub signer.pub '[{principal:"release",machine:"builder-a",public_key:($pub|rtrimstr("\n"))}]' > bindings.json
```

The verifier reads only its controlled file. Keys supplied by a candidate PR, comment or body have no authority. Replace a row on rotation and remove it on revocation. Duplicate bindings or reused keys fail verification. Every reader of the private key, including anyone holding a copy, can sign as the named identity on that machine.

**Sign and read.** First create an editable GitHub object to obtain its permanent node ID. Until assignment, protected identity stays unknown. The example uses an existing issue comment. For issues, PRs, comments and reviews use the original object from the corresponding REST API. Write the signed body back to that same object. The receiver retrieves the complete current object from an independently chosen GitHub API endpoint.

```sh
gh api "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" > object.json
# event.json contains only agent, session, model, parent, task, event, action, state and target.
# message.md holds the prose to publish.
jq -n --slurpfile e event.json --rawfile b message.md \
  '{event:$e[0],body:$b,principal:"release",machine:"builder-a"}' > request.json
chrono-instructions event-format --sign-key signer --source object.json < request.json > signed.md
jq -n --rawfile body signed.md '{body:$body}' | gh api --method PATCH \
  "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" --input - > /dev/null
gh api "repos/$OWNER/$REPO/issues/comments/$COMMENT_ID" | chrono-instructions event-read --trust bindings.json
```

On exit 0 require `authentication=verified` and the expected `principal`. Output includes `machine`, the nine-field `event` and API-derived `github`. Accounts showing MEMBER and NONE can represent the same signer. `github.author_id` and `author_association` describe the original author. A missing association is null. A third party may have edited the body. For sensitive operations, obtain the actor from trusted GitHub events or credentials and check current repository permissions and host policy. Unknown keys, mismatched sources, old records and failed signatures return nonzero. Keep identity unknown and never authorize from self-reported text after failure.

**Wire format.** Signed events use three lines with v5 opening and closing markers. Append `` · **principal** `NAME` · **machine** `NAME` `` to the summary. Both names match `[a-z0-9][a-z0-9._-]{0,99}`. Close with `<!-- /chrono-agent:v5 event=UUID sig=BASE64 -->`. Sign UTF-8 bytes of `node_id + LF + html_url + LF + decimal user.id + LF + body`. The last value runs from the first body byte through the last byte of the closing event UUID. Normalize CRLF to LF and permit a single final newline after the frame. Use OpenSSH SSHSIG v1, namespace `chrono-agent-v5`, Ed25519, SHA-512, an empty reserved field and standard padded Base64 of the binary SSHSIG.

`message_sha256` is the lowercase hexadecimal SHA-256 of that signed message. Deduplicate identical deliveries by `(principal, event.event)`. Before side effects, commit receipt and execution deduplication in one durable transaction or use the same idempotency key. Preserve conflicts between different signed messages under a single key. The reader verifies individual messages and cannot determine whether another process handled them. Confirm claimed results against original runs.

<a id="查看普通事件的发起机器"></a>
### Identify the originating machine for ordinary events

At session start on the originating device, check `command -v chrono-instructions`. For a trusted standalone installation, run `chrono-instructions machine`. A mise shim can stop at a project's trust check before the program starts. For that installation, locate the installed program offline and call it directly.

```sh
dir=$(MISE_OFFLINE=1 mise --no-config where http:chrono-instructions) &&
  "$dir/chrono-instructions" machine
```

Show the public name once in the first response. If lookup or execution fails, report the error and keep the name unknown. Never grant trust, install tools or guess a name for this step.

Omit `machine` from local ordinary event JSON for `event-format`. Both commands share a Rust resolver. A successful preview prints the name and one newline. The GitHub summary and `event-read` JSON carry that same value.

To override it, write a public alias such as `build-a` on one line in `~/.chrono-harness/machine`. A trailing LF or CRLF is optional. Unreadable, invalid or IP-like values exit 1 without echoing the input. Avoid real hostnames, domains and secrets. Configure the same alias for accounts sharing a public name.

Only when the file is absent, call `gethostname`, remove one trailing dot and lowercase ASCII capitals. Hash the ASCII string `chrono-instructions/github-event/hostname/v1`, one zero byte and the resulting hostname bytes with SHA-256. Split the first 36 bits high-first into four nine-bit indices into the [fixed list](crates/instructions/src/github_event.rs), numbered 0 through 511. Join the words with hyphens. For example, `studio-a` gives `cozy-wood-barn-raven`. No network lookup or disclosure of raw hostname, IP or system ID occurs. Configure an alias if lookup fails or returns an empty name.

Identical names produce identical results. Renames can change them. Set fixed aliases to distinguish machines or persist across renames. Assuming independent uniform digests, M = 512⁴ = 68,719,476,736. For n machines, the probability of at least one collision is 1 − ∏(1 − i/M) for i from 0 through n−1. It is about 0.00073% for 1,000 and 0.073% for 10,000. Anyone knowing a candidate hostname can recompute the result. Use ordinary events for correlation and v5 signatures for protected actions.

Preserve `machine` on forwarding or redelivery. New events on another machine use that machine's local name. Use the complete native session ID (`CODEX_THREAD_ID` for Codex), retaining it on resume. Generate a UUIDv4 once only if missing. Use the direct parent session or `-` for a root. Session IDs match `[A-Za-z0-9_][A-Za-z0-9_./:+-]*`. Use independent UUIDv4 values for task and event. Tasks may span sessions and models. A session may change models. Assign a fresh event to each action or state transition. Read the original body from the GitHub API. The conversions exit 0 on success or 1 on failure.

~~~sh
chrono-instructions event-format < event.json
gh api repos/OWNER/REPO/issues/NUMBER | jq -j .body | chrono-instructions event-read
chrono-instructions event-regex
~~~

Ordinary v6 events carry ten strings, `agent`, `session`, `model`, `parent`, `task`, `event`, `action`, `state`, `target` and `machine`. Machine names match `[a-z0-9][a-z0-9._-]{0,99}`. Use the runtime's current model ID or alias matching `[A-Za-z0-9][A-Za-z0-9._/@:+-]*`, such as `gpt-5.4` or `claude-opus-4-6`. Use `unknown` when unavailable. Omitting model also produces `unknown`. Leave a blank line after any prose, then append the full record. The page shows the middle summary. Opening and closing event IDs match. Session and task link multiple events.

~~~markdown
<!-- chrono-agent:v6 event=e1000000-0000-4000-b000-000000000000 parent=- task=a1000000-0000-4000-8000-000000000000 -->
**Agent** `codex/root` · **session** `058ca5a5-1923-4ec4-8cf6-74a1694a510d` · **model** `unknown` · **action** `review` · **state** `succeeded` · **target** `org/repo#12` · **machine** `build-a`
<!-- /chrono-agent:v6 event=e1000000-0000-4000-b000-000000000000 -->
~~~

`event-read` accepts LF or CRLF and one optional terminal newline. It checks a single complete final top-level record and distinct IDs. Quotations, fenced examples and nested HTML remain prose. Store the original author, object URL and creation time with the event.

`event-regex` exports a three-line expression for Python, PCRE2 and JavaScript. Groups 1 through 10 capture event, parent, task, agent, session, model, action, state, target and machine in order. `\1` requires the same closing UUID. Disable multiline, case-insensitive and dotall modes. For instance, use `re.fullmatch(pattern.rstrip("\n"), frame, flags=re.ASCII).groups()` in Python after identifying the top-level Markdown candidate. A copied record can still pass syntax checks. See the [expression](assets/instructions/github-event-v6.regex) and [complete rules](assets/instructions/catalog.json).

<a id="本仓检查"></a>
## Verify this repository

Run `mise run harness-setup` to select the latest stable Chrono tools and refresh the guide. Commit the intended changes, then run `mise exec -- ./check.sh` at the repository root. The local checker binds the [registered commands](.chrono-harness/ci/component.json) from this checkout’s mise selection and uses the base and candidate FILEMAP to select formatting, build, tests and proofs. It reads Verus compilation dependencies and compares the full production and independent expectation bytes with current inputs. GitHub's recovery unit uploads reports and compiler receipts. The `check` job reads these originals with `chrono-harness check --collect`. The CLI reports underlying failures.

- **Catalog.** Validation and per-output traversal share a Verus implementation. Traversal keeps declared root and reference order, returns exactly the original nodes required and puts dependencies first. Layouts select original bodies by section ID. Guides and feeds use this same list. Zero-byte bodies are omitted. Whitespace-only bodies can render in guides, but published rules must contain non-whitespace. Standard library trees compare full strings, Serde handles encoding and Rust trims Unicode whitespace. File reads, markers, networking and transactions have separate boundaries.
- **Publication.** Transaction changes exercise production and independent test proofs plus mid-publication rollback. A test build observes the current thread entering `publication_decision::repair` while checking restored files. Removing that production call triggers `E_VERUS_COVERAGE`. This covers the observed scenario. Other functions and optimized release binaries require their own execution evidence.
- **Events.** Two registered Verus roots support reading and writing. The CLI uses pulldown-cmark block types, source ranges and nesting to locate unique top-level markers and the last visible paragraph. It selects the versioned expression and uses Serde for JSON. The verified decision identifies malformed versions, compares both event IDs and checks independence of four IDs. The reader checks the separator. Formatting reads back nine common fields and the machine. Checks collect production and independent proofs plus native reader tests.
- **Selection.** Production and independent proofs compare full ID bytes and duplicate upstream rows, retaining upstream order. Sync rejects reserved delimiters before publication and preserves the existing guide on failure. JSON decoding, Unicode trimming, tree lookup, networking and file transactions have their own boundaries.

Use [chrono-pr](https://github.com/chrono-harness/chrono-harness-pr) for a specific PR and follow relevant reminders in its results. See [candidate status](.chrono-harness/USAGE.md#verify-a-candidate). Update behavior, acceptance and prerequisites in the implementation PR. Browse [the catalog](spec/catalog.json) from the entry repository with `mise exec -- chrono-spec list instructions`. See the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).

<a id="发布本仓二进制"></a>
## Release the binary

After source checks on `dev`, Release builds and publishes a preview for Linux x86_64 and macOS arm64. Select an existing public preview of this repository and run `gh workflow run release.yml --ref dev -f preview="$PREVIEW_TAG"`. The publisher verifies the tag, pinned source, repository CI and public asset digests and promotes the verified assets to stable. Adopters choose an installation version and verify their installation.

To restore this repository's install Action from an existing stable version, run `gh workflow run replay-install-action.yml --ref dev -f tag="$STABLE_TAG"`.

<a id="本地检查产物"></a>
## Retain check results

Native builds allocate a directory under `target/native-checks/` per run and remove it on normal completion. After forced interruption, configured hourly maintenance reclaims directories older than 24 hours when no process holds the lock. Archive needed failure originals within that window.

Unit and aggregate checks publish originals to their own operation directories. Successful operations release the Verus library and dependency file after judge readback. Reports have a 24-hour retention window. Preserve relative paths when archiving reports and referenced originals and read them back outside the checkout.

Run `mise run harness-maintain-checks` for one maintenance pass. Expired successful reports are released once read and delivery obligations end. Later passes reclaim unreferenced originals. Without operations or explicit maintenance, expired files can remain on disk.
