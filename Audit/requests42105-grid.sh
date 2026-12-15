#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDiagnosisPositiveTests
open Obligations.Audit BookDiagnosis.Positive BookFill.ChargeTests
open BookFill BookSanctionTests BookChronology
def extra : Obligations.Surety.Filing String String := { suit with atTime := ⟨9,0⟩ }
def key (ys : Lawsuits String String) :=
  (docket (receive cappedOut 5 partialSale) endDate 8 500 ys).history
example : key [suit] = key [suit,extra] := by rfl
def main : IO Unit := do
  let entries := [[],[suit],[later],[suit,extra]].bind fun ys =>
    [0,399,400,450,500].map fun n => (ys,n)
  let cases : List (Variant × Option Nat × Option Int) :=
    [(.registered,some 16,some 0),(.waiting,some 39,none),(.minimum,none,some 30),
     (.waiting,some 40,none),(.registered,some 16,some 31)]
  for (m,x,d) in cases do
    let mut qs : List (List (Lawsuits String String × Nat)) := [[]]
    for _ in [0:4] do
      for q in qs do
        IO.println (if batch m x d q then 1 else 0)
      qs := entries.bind fun e => qs.map fun q => e :: q
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
# Все возможные назначения для трёх различных входов на данной сетке.
sheets=[(0,n,500,n) for n in [400,450,500]]
entries=list(product(range(4),[0,399,400,450,500]))
counts=[0]*5
total=0
for i in range(5):
    for size in range(4):
        for q in product(entries,repeat=size):
            expected=int(i<3 and any(all(s[j]==n for j,n in q) for s in sheets))
            got=int(next(rows))
            assert got==expected,(i,q,got,expected)
            total+=1
            counts[i]+=got
assert next(rows,None) is None and total==42105
print("requests42105",total,*counts)
PY
