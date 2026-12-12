#!/usr/bin/env bash
set -euo pipefail

platform=$1
dist=$2
launcher=$(mktemp -d /tmp/instructions-build.XXXXXXXX)
trap 'rm -rf -- "$launcher"' EXIT
rustc --edition=2024 "$(dirname "$0")/build_release.rs" -o "$launcher/build"
"$launcher/build" "$0" "$platform" "$dist"
