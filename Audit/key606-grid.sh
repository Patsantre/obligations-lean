#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCaseKeyCompare
open Obligations Obligations.Audit BookCaseKey
open BookSync (history filing)
def main : IO Unit := do
  for n in [15,16] do
    for hold in [false,true] do
      for left in [false,true] do
        for right in [false,true] do
          for amount in [none,some 17,some 18,some 30] do
            let zs := fun i : Bool =>
              let base := if (if i then right else left) then second n () else filing n ()
              if i then {base with difference := amount} else base
            let lock := fun _ : Bool => hold
            let keys := fun _ : Bool => 0
            let docs := fun _ : Bool => BookSetoffIntake.evidence
            for d in [14,15,17,18,20,25,26] do
              let old := BookSync.check zs lock keys docs history d [false,true]
              let idx := fun i : Option Bool => match i with
                | none => 0
                | some false => 1
                | some true => 2
              let outcome := match compareCases zs lock keys docs history d [false,true] with
                | .rejected => "rejected"
                | .common => "common"
                | .split i j (.bank x y) => s!"bank {idx i} {idx j} {x} {y}"
                | _ => "unexpected"
              IO.println s!"{old} {outcome}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=passed=prior=multi=0
for wish,held,left,right,amount,d in product([15,16],range(2),range(2),range(2),[None,17,18,30],[14,15,17,18,20,25,26]):
    eligible=15<=d<=25 and (not held or wish==16)
    old=eligible and d==17 and amount in (None,17)
    ok=eligible and (left or d==17) and (right or amount in (None,d)) and (left!=right or amount in (None,17))
    if old: reason='common'
    elif not ok: reason='rejected'
    elif d!=17: reason=f'bank 0 1 {d} 17'
    else: reason=f'bank 0 2 {d} {amount}'
    actual=next(results).strip()
    assert actual==f'{str(bool(old)).lower()} {reason}',(wish,held,left,right,amount,d,actual,reason)
    n+=1
    passed+=bool(ok)
    prior+=bool(old)
    multi+=bool(ok and not old)
assert next(results,None) is None
print('key606',n,'prior',prior,'passed',passed,'additional',multi)
PY
cat > "$tmp/Mutations.lean" <<'LEAN'
import Audit.BookCaseKeyGround
open Obligations Obligations.Audit BookCaseKey BookFill.Intake
open BookSync (key file freeze history)
def broken (n : Nat) (_ : Unit) : Desk.Form String Nat :=
  let z := second 15 ()
  match n with
  | 0 => {z with bank := {z.bank with loss := 451}}
  | 1 => {z with bank := {z.bank with candidate := z.bank.ledger.principal}}
  | 2 => {z with price := {z.price with contract := "другое дело"}}
  | 3 => {z with bank := {z.bank with ledger := {z.bank.ledger with contract := {z.bank.ledger.contract with id := z.price.plan.clauseId}}}}
  | 4 => {z with bank := {z.bank with award := {z.bank.award with grossLiability := 1}}}
  | 5 => {z with fin := {z.fin with assignment := {z.fin.assignment with retained := 2001}}}
  | 6 => {z with difference := some 31}
  | _ => z
def main : IO Unit := do
  for n in [:8] do
    for d in [15,17,20,25] do
      let ok := BookCaseKey.check (broken n) (freeze false) key file history d [()]
      unless ok == (n == 7) do throw (IO.userError s!"wrong {n} {d} {ok}")
  IO.println "mutations 28 rejected, controls 4 accepted"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Mutations.lean"
