#!/usr/bin/env bash
# Запускать из любого каталога через bash /путь/к/Audit/run-systematic.sh.
set -euo pipefail

audit_dir=$(cd "$(dirname "$0")" && pwd)
repo_dir=$(git -C "$audit_dir" rev-parse --show-toplevel)
revision=323d2da7bac3d6dfb3449a07d9417482b12d41bc
scratch=$(mktemp -d "${TMPDIR:-/tmp}/obligations-audit.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake_bin=${LAKE:-$(command -v lake || true)}
if [[ -z "$lake_bin" ]]; then
  lake_bin="$HOME/.elan/bin/lake"
fi

git -C "$repo_dir" archive "$revision" | tar -x -C "$scratch"
cd "$scratch"
"$lake_bin" env lean --version
"$lake_bin" build

suites=(SystematicAudit SystematicPerformance SystematicSecurity SystematicSuccession
        SystematicLiability SystematicTransitions SystematicSecurityTransitions)
for suite in "${suites[@]}"; do
  echo "Checking Audit/$suite.lean"
  baseline="$audit_dir/Baseline323d2da/$suite.lean"
  if [[ -f "$baseline" ]]; then
    cp "$audit_dir/$suite.lean" "Audit/$suite.lean"
    "$lake_bin" env lean -o ".lake/build/lib/Audit/$suite.olean" "Audit/$suite.lean"
    "$lake_bin" env lean "$baseline"
  else
    "$lake_bin" env lean "$audit_dir/$suite.lean"
  fi
done
