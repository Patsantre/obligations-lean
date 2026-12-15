#!/usr/bin/env bash
# Run the complete grid suite from one Lake environment after check-model.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-$(mktemp -d)}
mkdir -p "$out"
out=$(realpath "$out")
export out
echo "$out"
"${LAKE:-lake}" env bash -eu -o pipefail <<'RUN'
# Every grid uses Lake only to run lean in the project environment.
# Reuse that environment and reject any other nested Lake command.
function run_grid_lean() {
  [[ "$1" == env && "$2" == lean ]] || return 64
  shift 2
  command lean "$@"
}
function lake() { run_grid_lean "$@"; }
export -f run_grid_lean lake
export LAKE=run_grid_lean
printf '%s\0' Audit/*-grid.sh | xargs -0 -P "${JOBS:-6}" -n1 bash -c '
  log="$out/${1##*/}.log"
  if bash "$1" > "$log" 2>&1; then
    echo "ok $1"
  else
    echo "failed $1" >&2
    exit 1
  fi
' grid
RUN
