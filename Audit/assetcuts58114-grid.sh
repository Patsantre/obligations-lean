#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAssetCutsComplete
open Obligations Obligations.Audit BookAssetCuts SecurityPayment

def assets : List (Asset Nat) :=
  [.money 7,.money 8,.shares 7,.shares 8,.bonds 7,.otherSecurity 7,.goods 7,.individual 7]
def bases : List Basis := [.payment,.loss,.penalty,.difference1062,.delivery,.scheduledPayment 1]

def code (v : Except Problem Nat) :=
  match v with
  | .ok n => n
  | .error .stale => 101
  | .error .notAdjacent => 102
  | .error .collision => 103
  | .error (.source .missingDebt) => 104
  | _ => 105

def main : IO Unit := do
  for a in assets do
    for b in assets do
      for k in bases do
        for n in [:5] do
          for d in [:5] do
            for m in [:5] do
              let s := transfer a b k n d m
              let left := ((lookup s 4).map DebtAccount.remaining).getD 88
              IO.println s!"{s.fund.held} {s.fund.used} {left}"
  for f in [false,true] do
    for old in [:71] do
      for new in [:71] do
        let (x,y) := (feesAt f old new).toOption.getD (99,99)
        IO.println s!"{x} {y} {matchesFee f old new x y} {matchesFee f old new (x+1) (y+1)}"
  for f in [false,true] do
    for day in [45,46,47,48] do
      for cut in [stamp,⟨48,0⟩] do
        IO.println (code ((reopen (cash f) ⟨day,3⟩ cut last buy .ordinary).map (·.claim.quantity)))
  for k in [1,2] do
    for day in [1,2,3,4] do
      for cut in [stamp,⟨48,0⟩] do
        IO.println (code ((reopen (stock k) ⟨day,1⟩ cut last shares .ordinary).map (·.claim.quantity)))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=0
def check(*expected):
    global count
    got=next(rows).strip()
    assert got==' '.join(map(str,expected)),(count,expected,got)
    count+=1
for a,b,k,n,d,m in itertools.product(range(8),range(8),range(6),range(5),range(5),range(5)):
    ok=a==b and a!=7 and ((a<2 and k!=4) or (a>=2 and k==4))
    used=min(n,d,m) if ok else 0
    check(n-used,used,d-used)
for f,x,y in itertools.product([False,True],range(71),range(71)):
    net=60-x-y if f else 0
    check(max(0,net),max(0,-net),'true','false')
for f,day,adj in itertools.product([False,True],range(45,49),[True,False]):
    check(104 if day==45 else 102 if not adj else 101 if day==46 else int(f))
for k,day,adj in itertools.product([1,2],range(1,5),[True,False]):
    check(104 if day==1 else 102 if not adj else 8 if k==2 else 101 if day==2 else 0)
assert count==58114 and next(rows,None) is None
print('assetcuts',count)
PY
