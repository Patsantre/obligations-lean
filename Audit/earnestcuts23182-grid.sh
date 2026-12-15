#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarnestCutsComplete
open Obligations Obligations.Audit BookEarnestCuts

def main : IO Unit := do
  for orig in [false,true] do
    for first in [false,true] do
      for r in [:41] do
        for row in [snapshot first (damage orig) r,result first (damage orig) r] do
          match row with
          | .ok (a,b,some x,some y) => IO.println s!"{a} {b} {x} {y}"
          | _ => IO.println "error"
      for x in [:19] do
        for y in [:57] do
          IO.println s!"{if fits orig first x y then 1 else 0} {if test orig first x y then 1 else 0}"
  for n in [:21] do
    for b in [:21] do
      for d in [:21] do
        for f in [false,true] do
          let s := ledger f n b d
          let (x,y) := balances s
          IO.println s!"{s.fund.held} {s.fund.used} {x.getD 88} {y.getD 88}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=0
def check(*expected):
    global count
    got=tuple(map(int,next(rows).split()))
    assert got==expected,(count,expected,got)
    count+=1
def post(fund,b,d,first):
    due=[b,d]
    for i in ([0,1] if first else [1,0]):
        while fund and due[i]:
            fund-=1
            due[i]-=1
    return fund,b+d-sum(due),*due
observed={k:{d:set() for d in (55,30)} for k in (17,5)}
for d,first in itertools.product([55,30],[False,True]):
    outcomes={17:set(),5:set()}
    for r,b in itertools.product(range(41),[17,5]):
        left,used,x,y=post(40-r,b,d,first)
        check(left+r,used,x,y)
        outcomes[b].add((x,y))
        observed[b][d].add((x,y))
    for xy in itertools.product(range(19),range(57)):
        check(*(int(xy in outcomes[b]) for b in (17,5)))
for n,b,d,f in itertools.product(range(21),range(21),range(21),[False,True]):
    check(*post(n,b,d,f))
before,after=[v[30]&v[55] for v in observed.values()]
assert before=={(17,y) for y in range(15,31)}
assert after=={(5,y) for y in range(15,31)}|{(0,y) for y in range(20,31)}
assert count==23182 and next(rows,None) is None
print('earnestcuts',count,len(before),len(after))
PY
