#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 Audit/verify-links.py --lean > "$tmp/Deps.lean"
"${LAKE:-lake}" env lean "$tmp/Deps.lean" > "$tmp/edges.tsv" || {
  grep -A4 'error:' "$tmp/edges.tsv" >&2
  exit 1
}
python3 Audit/verify-links.py "$tmp/edges.tsv" | cmp Audit/PointLinks.tsv -
echo 'Проверены связи 272 позиций с реестром 105 параграфов'
python3 Audit/verify-repair.py --lean > "$tmp/Repair.lean"
"${LAKE:-lake}" env lean "$tmp/Repair.lean" > "$tmp/references.tsv" || {
  head -12 "$tmp/references.tsv" >&2
  exit 1
}
python3 Audit/verify-repair.py "$tmp/edges.tsv" "$tmp/references.tsv" | cmp Audit/RepairSources.tsv -
echo 'Сверены источники ремонта, выбор трактовки и перенос решения по 105 параграфам'
