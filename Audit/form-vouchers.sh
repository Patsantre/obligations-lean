#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormSearch
open Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit Sales.Timed.OrderAudit.FromForm
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open ChargeTests BookSanctionTests

def packet (cash : Nat) (delta : Int) := Intake.Examples.sample policy none (some delta) cash 8
def formAt (cash : Nat) (delta : Int) (index : Nat) :=
  Intake.Desk.input (Intake.strip (packet cash delta)) index

def claims : Claims String :=
  ⟨Rival.proofAt 150,Rival.report 150,"доля 600",200,also ⟨5,3⟩,fun _ => 1000⟩

def assess (cash : Nat) (delta : Int) (index : Nat) (xs : List (Voucher String)) :=
  FromForm.run (receipts true) (formAt cash delta index) flag claims xs

run_cmd do
  let mut count := 0
  for i in List.range 33 do
    let delta := (Int.ofNat i) - 1
    let valid := 0 ≤ delta && delta ≤ 30
    for qty in [1199,1200,1201] do
      for index in [0,1] do
        let admitted := valid && qty == 1200 && index == 0
        for (docs,expected) in [(standard,true),(alternate,true),(swapped,false),
            (previous :: standard.reverse,true),([lotBRecord,previous,subsequent],false)] do
          let got := assess qty delta index docs
          let want := if admitted then some expected else none
          unless got == want do
            throwError "Сумма {qty}, разность {delta}, строка {index}, ожидалось {repr want}, получено {repr got}"
          count := count + 1
  Lean.logInfo m!"Проверено сочетаний формы, извещений и квитанций {count}"
  let form := formAt 1200 17 0
  let badDate := {form with onDay := 6}
  let badBank := {form with bank := {form.bank with loss := form.bank.ledger.contract.paid + 1}}
  let badTransfer := {form with transfer := {form.transfer with quantity := 0}}
  let badRisk := {form with deal := {form.deal with toRival := 0}}
  for altered in [badDate,badBank,badTransfer,badRisk] do
    unless (FromForm.run (receipts true) altered flag claims standard).isNone do
      throwError "Принята изменённая форма"
  unless (FromForm.run [] form flag claims standard).isNone &&
      (FromForm.run (receipts true) form (fun _ _ => false) claims standard).isNone do
    throwError "Принято дело без извещений или с другой очерёдностью"
  let rs := [previous.ref]
  let empty := FromForm.answers (receipts true) form flag {claims with face := fun _ => 0}
    rs previous.ref.key.1 ⟨5,2⟩ ⟨200,300⟩
  unless empty == some [] do throwError "Ожидалось отсутствие решений"
  Lean.logInfo "Проверены дата, банк, объём уступки, платёж сопернику, извещения, порядок и пустое множество решений"
LEAN
