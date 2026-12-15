#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLodgeTraceTests
open Obligations.Deposit
open Obligations.Audit.BookLodgeTrace

def event (k : Nat) : Event := match k % 5 with
  | 0 => .notifyCreditor
  | 1 => .creditorAsks
  | 2 => .debtorAsks
  | 3 => .payCreditor
  | _ => .refundDebtor

def label : Stage → Nat
  | .held => 0
  | .creditor => 1
  | .debtor => 2
  | .collected => 3
  | .returned => 4
  | .disputed => 5

def test (ed : Edition) (v : Venue) (xs : Rows) : Nat :=
  match sample ed v xs with
  | none => 99
  | some d => label (state d) + (if d.notified then 10 else 0) + d.credited 3 * 2 +
      (match d.incomePaidTo 3 2 .sarbashProposal with
        | some (.creditor,2) => 40
        | some (.debtor,2) => 80
        | _ => 0)

def main : IO Unit := do
  for size in [:5] do
    for code in [:15^size] do
      let xs := (List.range size).map fun i =>
        let k := code / 15^i % 15
        (1+k/5,event k)
      IO.println s!"{test .book2016 .notary xs} {test .sinceJune2018 .notary xs} {test .sinceJune2018 (.court true) xs}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
def simulate(events,mode):
    last=1
    notice=0
    asks=set()
    paid=0
    stage=0
    for k in events:
        day,e=divmod(k,5)
        if day+1<last:return 99
        last=day+1
        if not e:
            notice=10
            continue
        if paid or stage==5:return 99
        if e<3:
            if mode==1 and e==2 and 1 in asks:return 99
            asks.add(e)
            stage=(2,1,5)[mode] if len(asks)==2 else e
        else:
            if stage!=e-2:return 99
            paid=stage=e
    return stage+notice+{0:20,3:60,4:80}[paid]
total=diff=accepted=returned=collected=0
for size in range(5):
    for seq in product(range(15),repeat=size):
        expected=tuple(simulate(seq[::-1],mode) for mode in range(3))
        got=tuple(map(int,next(results).split()))
        assert got==expected,(seq,got,expected)
        total+=1
        diff+=len(set(got))>1
        accepted+=got[0]!=99
        returned+=got[0]%10==4
        collected+=got[0]%10==3
assert next(results,None) is None
print('logs',total,'book accepted',accepted,'refunded',returned,'collected',collected,'different',diff)
PY
