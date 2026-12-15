#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSourceOrdersComplete
open Obligations.Audit BookSourceOrders BookPriority BookDiagnosis.Positive BookFill BookFill.ChargeTests
def flags (k : Nat) : Status :=
  match k%4 with
  | 0 => .absent
  | 1 => .applicable
  | 2 => .excluded
  | _ => .unknown
def lookupStatus (i : Level) : List Level → Nat → Status
  | [],_ => .absent
  | j::js,k => if i == j then flags k else lookupStatus i js (k/4)
def amountFor (i : Level) : Nat
  := match i with
  | .named | .supply | .enrichment | .tort => 400
  | .obligations => 500
  | .principles | .transactions => 399
  | _ => 450
def output (ls : Requests (BookChronology.Lawsuits String String)) (d : Int) : IO Unit := do
  let a := once (some 16) (some d) ls .registered
  let b := each (some 16) (some d) ls .registered
  if a != (b && ls.all (fun u => consistentAmount u.2)) then throw (IO.userError "choice")
  if a != checkOne (some 16) (some d) ls .registered || b != checkAll (some 16) (some d) ls .registered then
    throw (IO.userError "comparison")
  IO.println s!"{(ls.all (fun u => coveredAll u.2)).toNat} {b.toNat} {a.toNat} {(branches ls).length}"
def main : IO Unit := do
  for o in [Origin.supply,.namedContract,.tort,.enrichment,.corporate,.restitution] do
    for k in [0:4^(route o).length] do
      let q : Question := ⟨o,fun i => lookupStatus i (route o) k,none,amountFor,none,some 450,none⟩
      output (single q) 15
  let set := [stableQuote,unresolved,noUsage,clash,quote 500 500 (some 500),
    {stableQuote with data := fun _ => .absent,custom := none,usual := some 0},
    {stableQuote with data := fun _ => .absent,otherAct := some 400,custom := some 0},
    {stableQuote with data := fun _ => .absent,usual := some 400}]
  for q in set do
    for r in set do
      for y in [[],[suit],[later],[suit,extra]] do
        for z in [[],[suit],[later],[suit,extra]] do
          for d in [-1,0,30,31] do
            output [(y,q),(z,r)] d
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*4
sheets=[(0,n,500,n) for n in range(400,501)]
def verify(keys,options,d):
    branches=list(product(*options))
    ok=all(all(v for v in branch) for branch in branches)
    def matches(sheet,branch):
        return all(all(sheet[i]==v for v in vals) for i,vals in zip(keys,branch))
    each=ok and 0<=d<=30 and all(any(matches(s,b) for s in sheets) for b in branches)
    once=each and any(all(matches(s,b) for b in branches) for s in sheets)
    got=list(map(int,next(rows).split()))
    assert got==[ok,each,once,len(branches)],(keys,options,d,got)
    counts[0 if not ok else 1 if not each else 2 if not once else 3]+=1
for amounts in [[400,450,450,500,399,450,399],[400,450,500],[400,500],[400,500],[450,500],[450,500]]:
    for k in range(4**len(amounts)):
        statuses=[(k//4**i)%4 for i in range(len(amounts))]
        seen=set()
        for filled in product(*[range(3) if s==3 else [s] for s in statuses]):
            seen.add(next(((i,s) for i,s in enumerate(filled) if s),(-1,0)))
        opts=[(amounts[i] if s==1 else 450,) for i,s in seen]
        verify([1],[opts],15)
variants=[[(450,)]*3,[(400,),(450,),(500,)],[(400,),(),(500,)],[(500,450),(500,),(500,450)],
          [(500,)]*3,[(0,)],[(400,)],[(450,400)]]
for q,r,y,z,d in product(variants,variants,range(4),range(4),[-1,0,30,31]):
    verify([y,z],[q,r],d)
assert next(rows,None) is None and sum(counts)==20608 and all(counts)
print('sourceorders20608',*counts)
PY
