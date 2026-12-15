#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLifePairs
open Obligations.Surety Obligations.Audit BookLife BookFill.ChargeTests
def code : Status → String
  | .error e => if e = .changeAfterExpiry then "late" else "error"
  | .amount n => toString n
  | .uncertain n m => s!"{n}+{m}"
  | .ended => "end"
  | .awaiting => "wait"
  | .shape => "shape"
def main : IO Unit := do
  let changes := [none,some (change 2400 false),some (change 2400 true),some (change 1600 false)]
  let persons : List (Change.Succession String) :=
    [.none,.debtTransfer (transfer 6 6),.debtTransfer (transfer 6 7),
     .debtTransfer (transfer 8 9),.death 3 ⟨"Н",40,0⟩ true,.reorganization 3 "Н"]
  let terms : List Deadline.Duration :=
    [.absent,.fixed ⟨1,1,2,by decide⟩,.fixed ⟨1,1,3,by decide⟩]
  let journals := [[],[suit],[fourth],[later],[{suit with atTime := endDate}],early,late]
  for a in changes do
    for p in persons do
      for rs in [[],[refusal 1000],[refusal 1300],[refusal 500],[refusal 1000 false]] do
        for t in terms do
          let f : Facts := ⟨a,p,rs,t,none⟩
          for y in journals do
            IO.print (code (result f y))
            for n in [0,200,400,450,500] do
              let q := [(y,n)]
              let raw := strict .registered (some 16) none f q
              let net := check .registered (some 16) none f q
              IO.print (if raw then (if net then " B" else " !") else if net then " S" else " -")
            IO.println ""
          for n in [0,200,400,450,500] do
            for m in [0,200,400,450,500] do
              let q := [(early,n),(late,m)]
              IO.println s!"{strict .registered (some 16) none f q} {check .registered (some 16) none f q}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
amounts=[0,200,400,450,500]
journals=[[],[(3,700)],[(4,700)],[(6,700)],[(7,700)],[(3,400),(3,700)],[(3,400),(4,700)]]
# Единицы долга пронумерованы с нуля. К дню 3 оплачены первые 1100.
def status(k,p,ref,last,ys):
    face=[2100,2400,2400,1600][k]
    if k==2 and last==2:return 'late'
    if p==2:return 'end'
    if p==3:return 'wait'
    if ref==face-1100:return '0'
    covered=2100 if k==1 else face
    # При несогласованном увеличении новые 300 единиц не обеспечены.
    remaining=set(range(1100,covered))
    other=set(range(covered,face))
    for i in (sorted(other)+sorted(remaining))[:300]:
        remaining.discard(i)
    firm=set()
    possible=set()
    for day,size in ys:
        if day>last:continue
        paid=1100 if day<=5 else 1400
        units=set(range(paid,paid+size)) & remaining
        possible.update(units)
        if day<7:firm.update(units)
    lo=min(500,len(firm))
    hi=min(500,len(possible))
    return str(lo) if hi==lo else f'{lo}+{hi-lo}'
def grade(v,n,j):
    if v=='end':v='0'
    if v!=str(n):return '-'
    low=[0,400,400,500,0,400,400][j]
    high=0 if j==0 else 500
    return 'B' if low<=n<=high else 'S' if n<=high else '-'
counts=[0]*5
for case in product(range(4),range(6),[None,1000,1300,500,-1],[366,2,3]):
    vs=[status(*case,ys) for ys in journals]
    for j,v in enumerate(vs):
        want=[v]+[grade(v,n,j) for n in amounts]
        got=next(rows).split()
        assert got==want,(case,j,got,want)
        counts[0]+=1
        counts[1]+=want[1:].count('B')
        counts[2]+=want[1:].count('S')
    for n,m in product(amounts,repeat=2):
        first,second=grade(vs[5],n,5),grade(vs[6],m,6)
        same=first==second=='B' and n==m
        stages=first!='-' and second!='-'
        got=next(rows).split()
        assert got==[str(same).lower(),str(stages).lower()],(case,n,m,got,same,stages)
        counts[3]+=int(same)
        counts[4]+=int(stages)
assert next(rows,None) is None and counts[0]==2520
print("lifespan21600",*counts)
PY
