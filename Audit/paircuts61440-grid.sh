#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPairCutsComplete
open Obligations Obligations.Audit IndependentGuarantee BookPairCuts BookAutonomyCuts

def main : IO Unit := do
  for r in [false,true] do
    for p in [false,true] do
      for a in [false,true] do
        for i in [:3] do
          let k := match i with
            | 0 => AssignmentClause.prohibited
            | 1 => .withConsent
            | _ => .withoutConsent
          let f := dossier r p a k
          for x in [:32] do
            let file := {f with caseData := dataAt x}
            for n in [0,1,5,15,17,20,25,30] do
              for t in [:5] do
                for who in [0,3] do
                  let q := {request price n with fromParty := who}
                  let v := display (file.claim ⟨q,t⟩ ⟨15,3⟩)
                  IO.println s!"{r.toNat} {p.toNat} {a.toNat} {i} {x} {n} {t} {who} {v}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
counts=[0]*5
for args in itertools.product(range(2),range(2),range(2),range(3),range(32),(0,1,5,15,17,20,25,30),range(5),(0,3)):
    r,p,a,i,x,n,t,who=args
    moved=p and (i==2 or (i==1 and a))
    owner=3 if moved and t>3 else 0
    recipient=3 if moved else 0
    due=min(max(25-x,0),n)
    if r: v=998
    elif moved and t==3: v=999
    elif who!=owner or not due: v=0
    else: v=100*recipient+due
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+(v,),(args,actual,v)
    counts[0 if not v else 1 if v<100 else 2 if v<400 else 3 if v==998 else 4]+=1
assert next(rows,None) is None
print('paircuts',sum(counts),*counts)
PY
