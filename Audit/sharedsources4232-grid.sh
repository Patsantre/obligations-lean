#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSharedSourcesComplete
open Obligations.Audit BookSourceOrders BookSharedSources BookPriority
open BookFill BookFill.ChargeTests
def report (rs : List FileRow) (delta : Int) : IO Unit := do
  let after := outcome .registered (some 16) (some delta) rs .after
  let before := outcome .registered (some 16) (some delta) rs .before
  IO.println s!"{after} {before}"
def main : IO Unit := do
  let qs := [unresolved,stableQuote,noUsage,clash,opposite,known .absent,known .applicable,known .excluded]
  let ys := [[],[suit],[later],[suit,extra]]
  for q in qs do
    for r in qs do
      for y in ys do
        for z in ys do
          for k in [0,1] do
            report [⟨y,q,key 0⟩,⟨z,r,key k⟩] 15
  for a in qs do
    for b in qs do
      for c in qs do
        for keys in [(0,0),(0,1),(1,1),(1,2)] do
          report [entry a 0 false,entry b keys.1 true,entry c keys.2 false] 30
  for q in qs do
    for r in qs do
      for k in [0,1] do
        report [entry q 0 false,entry r k true] 31
  for i in [0:4] do
    let q := {unresolved with
      origin := Origin.supply
      data := fun l => match l with
        | .supply | .sale => Status.unknown
        | .obligations => .applicable
        | _ => .absent
      byLaw := fun l => match l with
        | .supply => 400
        | .sale => 399
        | _ => 500}
    let ids := fun l => match l with
      | Level.supply => 0
      | .sale => i
      | _ => key 7 l
    report [⟨[suit],q,ids⟩] 15
  report [] 0
  report [] 31
  report ((List.range 20).map fun _ => entry unresolved 0 false) 15
  report ((List.range 20).map fun _ => entry stableQuote 0 false) 15
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
counts=[0]*5
# Статусы по порядку — отсутствует, применим, исключён.
def demands(q,s):
    if q==1:return [450]
    if q==2 and s==2:return []
    if q==3:return [500] if s==2 else [450,500]
    if q==4:return [[400],[500],[450]][s]
    return [[500],[400],[450]][s]
def expected(rs,delta):
    possible=[]
    for f in product(range(3),repeat=1+max((k for _,_,k in rs),default=-1)):
        if any(q>=5 and f[k]!=q-5 for _,q,k in rs):continue
        choices=[(j,demands(q,f[k])) for j,q,k in rs]
        if any(not ns for j,ns in choices):possible.append(set());continue
        possible.append({n for n in range(400,501)
            if all((0,n,500,n)[j]==x for j,ns in choices for x in ns)})
    if not possible:return (0,0)
    if not 0<=delta<=30:return (1,1)
    return (3 if all(possible) else 2,3 if set.intersection(*possible) else 2)
def check(answer,label):
    got=tuple(map(int,next(rows).split()))
    assert got==answer,(label,got,answer)
    counts[[(0,0),(1,1),(2,2),(3,2),(3,3)].index(got)]+=1
for q,r,y,z,k in product(range(8),range(8),range(4),range(4),range(2)):
    rs=[(y,q,0),(z,r,k)]
    check(expected(rs,15),rs)
for a,b,c,(j,k) in product(range(8),range(8),range(8),[(0,0),(0,1),(1,1),(1,2)]):
    rs=[(1,a,0),(3,b,j),(1,c,k)]
    check(expected(rs,30),rs)
for q,r,k in product(range(8),range(8),range(2)):
    rs=[(1,q,0),(3,r,k)]
    check(expected(rs,31),rs)
for i in range(4):
    sums=set()
    for f in product(range(3),repeat=i+1):
        sums.add(400 if f[0]==1 else 450 if f[0]==2 else [500,399,450][f[i]])
    check((3 if min(sums)>=400 else 2,2),i)
for rs,d in [([],0),([],31),([(1,0,0)]*20,15),([(1,1,0)]*20,15)]:check(expected(rs,d),rs)
assert next(rows,None) is None and sum(counts)==4232 and all(counts)
print('sharedsources4232',*counts)
PY
