#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCostRegisterComplete
open Obligations Obligations.Audit BookCostRegister PerformanceCosts
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def index : Source → Nat
  | .statute => 0
  | .otherLegalAct => 1
  | .contract => 2
  | .natureOfDuty => 3
  | .custom => 4
  | .otherUsualRequirement => 5

def data (i : Item) (n : Nat) : Version := fun j s =>
  if i = j then
    match n / 3 ^ index s % 3 with
    | 1 => some .debtor
    | 2 => some .creditor
    | _ => none
  else none

def main : IO Unit := do
  for n in List.range 729 do
    for i in items do
      let v := data i n
      for w in [base,assigned .bank,assigned .delivery,assigned .materials] do
        for p in [(0,0),(9,9),(8,1),(17,26)] do
          for b in [false,true] do
            let a := check 15 (exampleFile 6) none Bill single [] [] (sample v) [sample w] b p
            let t := (result b p v).1
            IO.println s!"{a} {t.1} {t.2}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
counts=[0]*4
for n in range(729):
    flags={n//3**k%3 for k in range(6)}-{0}
    for i,j,(d,m),b in itertools.product(range(3),range(-1,3),[(0,0),(9,9),(8,1),(17,26)],[False,True]):
        a,x,y=next(rows).split()
        if len(flags)>1:
            assert a=='false'
            counts[0]+=1
            continue
        costs=[9,d,m,0]
        k=i if 2 in flags else -1
        assert (int(x),int(y))==(sum(costs)-costs[k],costs[k])
        ok=k==j or (not b and costs[k]==costs[j])
        assert (a=='true')==ok,(n,i,j,d,m,b)
        counts[1 if k==j else 2 if ok else 3]+=1
assert not list(rows) and sum(counts)==69984
print('costregister69984',*counts)
PY
