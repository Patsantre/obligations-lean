#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLossRange
open Obligations.Audit BookLossRange
def main : IO Unit := do
  for n in List.range 451 do
    if h : n ≤ 450 then
      let c := observedCase n h
      let hits := (List.range 451).filter fun d => BookBankGap.passes c (Int.ofNat d)
      IO.println s!"{n} {hits}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/data"
python3 - "$tmp/data" <<'PY'
from pathlib import Path
import json,sys
expected=[[] for _ in range(451)]
for bank in range(31):
    for principal in range(421):
        expected[bank+principal].append(bank)
lines=Path(sys.argv[1]).read_text().splitlines()
assert len(lines)==451
for n,line in enumerate(lines):
    k,hits=line.split(' ',1)
    assert int(k)==n and json.loads(hits)==expected[n],n
print('loss203401',451**2,'accepted',sum(map(len,expected)),'losses',len(lines))
PY
