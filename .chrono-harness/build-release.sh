#!/usr/bin/env bash
set -euo pipefail

platform=$1
dist=$2
cargo build --release --locked --manifest-path crates/instructions/Cargo.toml
binary="$CARGO_TARGET_DIR/release/chrono-instructions"
"$binary" --help
host="$RUNNER_TEMP/guide"
mkdir -p "$host/.chrono-harness"
echo '{"mode":"off"}' > "$host/.chrono-harness/rules.json"
echo 'Local setup.' > "$host/CLAUDE.md"
"$binary" sync-rules --host-root "$host"
target=$(readlink "$host/AGENTS.md")
cargo run --quiet --locked --release --manifest-path crates/instructions-tests/Cargo.toml \
  --example release_observation -- "$target" "$host/AGENTS.md"
cp "$binary" "$dist/chrono-instructions-$platform"
