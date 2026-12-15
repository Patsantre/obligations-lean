#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPrioritySheetComplete
open Obligations Obligations.Audit BookChoiceGroups BookPrioritySheet
open BookRemedyRegister (exampleFile)

def factsOf (n : Nat) : Facts :=
  let b := fun k => (n / (2^k)) % 2 == 1
  (⟨b 0,b 1,b 2⟩,⟨b 3,b 4,b 5,b 6⟩)

def why : Reason → Nat
  | .special => 1
  | .nature => 2
  | .general => 0
  | .protectedInterest t p => 2 + t.toNat + 2*p.toNat

def money (v : Option Positions) : Nat :=
  match v with
  | none => 999
  | some f => [f .beforeReceipt,f .receipt].foldl (fun a u =>
      64*a + 16*u.remaining + 4*u.demandablePastDue.certain + u.demandablePastDue.possible) 0

def compareCases (x y : Facts) (d : Int) (ns : BookChoiceGroups.Mail) : Nat :=
  let g := some [3,0]
  let f := exampleFile 6
  let pass := passes d f g Bill twoOfFive ns [] x [y]
  let full := audit d f g Bill twoOfFive ns [] x [y]
  pass.toNat + 2 * full.toNat

def main : IO Unit := do
  for i in List.range 128 do
    let x := factsOf i
    let (a,b) := signature x
    let (c,d) := reasons x
    for part in [false,true] do
      let u := money (result x.2 .sarbash part)
      let v := money (result x.2 .deferred part)
      IO.println s!"{a} {b.toNat} {why c} {why d} {u} {v}"
    for j in List.range 128 do
      let y := factsOf j
      let ns : BookChoiceGroups.Mail := [⟨.debtor,[0,3],true⟩]
      let codes := [compareCases x y 0 ns, compareCases x y 30 ns,
        compareCases x y 31 ns, compareCases x y 15 rival]
      IO.println (codes.foldl (fun a n => 4*a+n) 0)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product, permutations
import sys
rows=iter(open(sys.argv[1]))
def data(i):
    s,n,ok,r,k,t,p=[bool(i & (1<<j)) for j in range(7)]
    pay=0 if s or n else 1+ok
    why=1 if s else 2 if n else 0
    exit=1 if r else 2 if k else 2+t+2*p if t or p else 0
    return pay,int(not exit),why,exit
def pos(part,defer):
    # First cut has an unchanged balance, receipt has already reduced the debt at the second cut.
    before=part if defer else 3
    return (3*16+5*before)*64+21*part
counts=[0]*4
for i in range(128):
    x=data(i)
    for part in range(2):
        expected=(*x,*[pos(part,r) if x[1] else 999 for r in range(2)])
        assert tuple(map(int,next(rows).split()))==expected,(i,part,expected)
    for j in range(128):
        y=data(j)
        grade=0 if x[:2]!=y[:2] else 1 if x!=y else 3
        expected=0
        for n in (grade,grade,0,0):
            expected=4*expected+n
            counts[n]+=1
        got=int(next(rows))
        assert got==expected,(i,j,got,expected)
assert sum(counts)==65536 and next(rows,None) is None
print('prioritysheet65536',*counts,'timelines',256)
PY
