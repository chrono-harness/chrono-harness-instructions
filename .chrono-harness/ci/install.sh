#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') asset=chrono-host-bootstrap-linux-x86_64 ;;
    'Darwin arm64') asset=chrono-host-bootstrap-macos-aarch64 ;;
    *) echo 'Unsupported runner platform' >&2; exit 1 ;;
esac
case $0 in */*) directory=${0%/*} ;; *) directory=. ;; esac
CHRONO_PUBLIC_SH_ENTRY=$0 "$directory/seeds/$asset" ci-install-component-v1 "$directory/component.json" || exit "$?"
# The installer exports the installed tool directory to CI. Use that Verus
# directly so its sibling binaries and proof libraries resolve from the release.
if [ -L .chrono-harness/bin/verus ]; then
    unlink .chrono-harness/bin/verus
fi
