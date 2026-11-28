#!/usr/bin/env bash
# Build the named Lean modules at low priority, from the repository root.
#   usage: scripts/build.sh AhlbergHoffman.Some.Module [...]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$here"
if [ "$#" -eq 0 ]; then echo "usage: scripts/build.sh <Module> [...]" >&2; exit 2; fi
exec nice -n 5 lake build "$@"
