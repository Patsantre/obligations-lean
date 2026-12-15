#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderVoucherTotals
open Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Obligations.Audit.BookFill.ChargeTests
open Timeline.Slices.Vouchers
open Obligations.Subsidiary (Portion)

def spans (lo hi : Nat) : List Portion := if lo < hi then [⟨lo,hi⟩] else []

def pieces (i j : Nat) := spans i (i+2) ++ spans j (j+1)
def points (xs : List Portion) :=
  (List.range 6).filter fun n => xs.any fun p => p.lo ≤ n && n < p.hi

def stub (v : Voucher String) (ps : List Portion) : Voucher String :=
  let n := (points ps).length
  ⟨{v.ref with gross := n,credit := n,scope := none},ps⟩

run_cmd do
  let delta : Observed := ⟨0,by decide⟩
  let mut old := 0
  let mut documented := 0
  for k in List.range 251 do
    let a := {previous with spans := spans 200 (200+k)}
    let b := {subsequent with spans := spans (200+k) 450}
    let docs := [lotARecord,lotBRecord,a,b]
    let summary := Timeline.Slices.run delta 150 (ledger docs)
    let detail := checkAll delta docs
    unless summary == some true && detail == some (decide (k = 100)) do
      throwError "Расхождение на границе {k}"
    if summary == some true then old := old + 1
    if detail == some true then documented := documented + 1
  Lean.logInfo m!"251 разбивка, по общей сумме приняты {old}, по квитанциям {documented}"
  let mut casesChecked := 0
  let mut pass := 0
  for i in List.range 5 do
    for j in List.range 6 do
      for k in List.range 5 do
        for l in List.range 6 do
          let a := stub previous (pieces i j)
          let b := stub subsequent (pieces k l)
          let docs := [a,b,a]
          let want := (points a.spans).all fun u => !(points b.spans).contains u
          unless inspect (fun _ => 6) docs == want do
            throwError "Расхождение в проверке участков {i}, {j}, {k}, {l}"
          if want then
            unless totalCredit docs previous.ref.key.1 ⟨6,2⟩ ==
                (points (a.spans ++ b.spans)).length do throwError "Повторный зачёт"
            pass := pass + 1
          casesChecked := casesChecked + 1
  Lean.logInfo m!"Пар документов {casesChecked}, совместимы {pass}"
  let x := subsequent.ref
  for bad in [{x with time := ⟨6,3⟩},{x with payee := .other "Ц"},{x with gross := 151},
              {x with credit := 149},{x with key := (x.key.1,.inr "иная квитанция")}] do
    unless checkAll delta [lotARecord,lotBRecord,previous,{subsequent with ref := bad}] == some false do
      throwError "Принята подмена реквизитов"
  unless checkAll delta (previous :: standard.reverse) == some true &&
      checkAll delta [previous,lotBRecord,subsequent] == some false &&
      checkAll delta [{subsequent with spans := [⟨300,370⟩,⟨350,450⟩]},previous,lotBRecord,lotARecord] == some true do
    throwError "Ошибка обработки копии, пропуска или пересечения внутри документа"
  Lean.logInfo "Проверены изменения пяти реквизитов, копия, пропуск и повтор участка в одном документе"
LEAN
