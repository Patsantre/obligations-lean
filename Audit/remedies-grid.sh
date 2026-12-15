#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRemediesTests
open Obligations Obligations.Audit.BookRemedies ChoiceOfPerformance

def resultCode : Option Goods → Nat
  | none => 0
  | some .deliver => 1
  | some .reducePrice => 2
  | some .repairFree => 3
  | some .reimburseRepair => 4

def main : IO Unit := do
  let actors := [Holder.debtor,.creditor,.thirdParty]
  let flags := [false,true]
  let acts := [Goods.deliver,.reducePrice,.repairFree,.reimburseRepair]
  let mut ns : Array (Notice Goods) := #[]
  for a in actors do
    for g in acts do
      for b in flags do
        ns := ns.push ⟨a,g,b⟩
  for x in ns do
    for y in ns do
      for z in ns do
        IO.println (resultCode (required .defective [x,y,z]))
  for c in flags do
    for a in actors do
      for w in [Work.original,.correct,.redo] do
        for good in flags do
          for loss in [:21] do
            for paid in [:21] do
              let out := account ⟨c,a,.perform w,good,loss,paid⟩
              IO.println s!"{out.accept} {out.lossDue.getD 99} {out.credited}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
people = ['debtor','creditor','third']
flags = [False, True]
orders = balances = 0
for messages in product(product(people,range(1,5),flags),repeat=3):
    permitted = [g for a,g,ok in messages if ok and a=='creditor' and g in (2,3,4)]
    expected = permitted[0] if permitted else 0
    value = int(next(results))
    if value != expected:
        raise ValueError((messages,value,expected))
    orders += 1
for row in product(flags,people,['original','correct','redo'],flags,range(21),range(21)):
    claim, actor, item, proper, loss, paid = row
    value = next(results)
    if claim and actor=='debtor' and item=='redo' and proper:
        outstanding = max(0,loss-paid)
        expected = f'true {outstanding} {loss-outstanding}'
    else:
        expected = 'false 99 0'
    if value != expected:
        raise ValueError((row,value,expected))
    balances += 1
if next(results,None) is not None or (orders,balances)!=(13824,15876):
    raise ValueError((orders,balances))
print("Проверены последовательности сообщений", orders, "и варианты расчёта", balances)
PY
