#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReviewCutsComplete
open Obligations Obligations.Audit IndependentGuarantee Presentation Examination BookReviewCuts

def formal : Assessment Nat → Nat
  | .complete ⟨30,5⟩ ⟨d,1⟩ => 100+d
  | .outsidePeriod => 2
  | .defective (.missing 8) => 3
  | .defective .ground => 4
  | _ => 500

def cash : Option (Obligation Nat (Transfer Nat)) → Nat
  | none => 0
  | some ⟨2,3,.perform ⟨.money 7,17⟩⟩ => 17
  | _ => 500

def main : IO Unit := do
  for m in [:3] do
    let mode := if m == 0 then none else some (m == 1)
    for b in [false,true] do
      for s in [:3] do
        let sup := if s == 0 then Supplements.together else if s == 1 then .linked else .unresolved
        for r in [false,true] do
          for l in [0,4,5,6] do
            for d in [99,0,1,3,5,30,31] do
              for a in [31,32] do
                let f := file mode b sup (if r then .receipt else .dispatch)
                  (if l == 0 then none else some l) (if d == 99 then none else some d) a
                let (u,v) := match fromPaper f 17 now with
                  | .ok (z,n) => (formal z,cash n)
                  | .error (.source (.presentation .supplementScope)) => (5,0)
                  | _ => (500,0)
                let (i,j) := match schedule f 17 now with
                  | .ok (.running _ w) => (w.first,w.last)
                  | .error .enclosuresUnproved => (6,0)
                  | .error (.reviewClause _) => (7,0)
                  | _ => (500,0)
                let (x,y) := match feed f with
                  | .ok (some (z,n)) => (formal z,cash n)
                  | .error .enclosuresUnproved => (6,0)
                  | .error (.reviewClause _) => (7,0)
                  | .error (.caseData (.source (.presentation .supplementScope))) => (5,0)
                  | _ => (500,0)
                IO.println s!"{m} {b.toNat} {s} {r.toNat} {l} {d} {a} {u} {v} {i} {j} {x} {y}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import itertools,sys
rows=iter(open(sys.argv[1]))
total=diverge=excluded=unknown=paid=0
for args in itertools.product(range(3),range(2),range(3),range(2),(0,4,5,6),(99,0,1,3,5,30,31),(31,32)):
    m,b,s,r,l,d,a=args
    days=5 if d==99 else d
    receipt=a if m==1 else 31
    if s==0: raw=(4,0)
    elif not b: raw=(3,0)
    elif s==2: raw=(5,0)
    elif r or l==4: raw=(2,0)
    else: raw=(100+a,17)
    if m==0 and a>31: clock=(6,0)
    elif days not in range(1,31): clock=(7,0)
    else: clock=(receipt+1,receipt+days)
    if clock[1]==0: verdict=clock
    elif m==0: verdict=(6,0)
    elif m==2: verdict=(4,0)
    else: verdict=raw
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+raw+clock+verdict,(args,actual,raw,clock,verdict)
    total+=1
    diverge+=raw!=verdict
    excluded+=m==2 and raw[1]==17 and verdict==(4,0)
    unknown+=m==0 and raw[1]==17 and verdict==(6,0)
    paid+=verdict[1]==17
assert next(rows,None) is None
print('reviewcuts',total,diverge,excluded,unknown,paid)
PY
