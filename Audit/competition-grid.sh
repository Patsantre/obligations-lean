#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompetitionTests
import Audit.BookOrderLiteral
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Obligations.Audit.BookFill.ChargeTests
open Obligations.Audit.BookSanctionTests
open Timeline Portfolio

def bruteLedger (strict : Bool) (s b : Nat) : List Portfolio.Sale → Bool
  | [] => true
  | x :: xs => (List.range (s+1)).any fun left =>
      (List.range (b+1)).any fun held =>
        left + held == x.balance && x.acquired ≤ left &&
        (!strict || left - x.acquired == x.balance - x.acquired) &&
        bruteLedger strict (left - x.acquired) (held + x.acquired) xs

run_cmd do
  let j := (eventFile policy ⟨0,by decide⟩ true true).journal
  let rows := receipts true
  let mut accepted := 0
  for q in List.range 801 do
    let vs := two (q+1)
    unless Timeline.audit j rows vs (fun _ _ => true) [false,true] == some true do
      throwError "Ошибка хронологии при {q+1}"
    let want := some (decide (q+1 ≤ 200))
    unless checkBook j rows vs [false,true] == want &&
        checkBook j rows vs [true,false,true] == want do
      throwError "Расхождение по двум договорам при {q+1}"
    unless fullCheck j rows vs [false,true] == some false do
      throwError "Завышен остаток цедента при {q+1}"
    if want == some true then accepted := accepted + 1
  Lean.logInfo m!"Два договора, из 801 принято {accepted}"
  let mut count := 0
  let mut good := 0
  let mut literalCount := 0
  let steps := (List.range 5).bind fun n => (List.range 5).map fun q => Portfolio.Sale.mk n q
  for x in steps do
    for y in steps do
      for z in steps do
        let xs := [x,y,z]
        let wanted := bruteLedger false 4 0 xs
        unless test 4 xs == wanted do throwError "Расхождение в цепочке {count}"
        let exactDoc := bruteLedger true 4 0 xs
        unless strictTest 4 xs == exactDoc do throwError "Расхождение по документам {count}"
        if exactDoc then literalCount := literalCount + 1
        count := count + 1
        if wanted then good := good + 1
  Lean.logInfo m!"Цепочек {count}, совместимы {good}, с точными остатками {literalCount}"
LEAN
