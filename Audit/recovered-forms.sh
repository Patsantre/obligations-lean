#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderFormCommonUnionCalendarCourtExplain
open Obligations.Audit Obligations.Audit.BookFill
open Sales.Timed.OrderAudit Sales.Timed.OrderAudit.FromForm
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open ChargeTests BookSanctionTests Events

def request (t : BookSanctions.Terms String String) (delta : Option Int) : Common.Request String Nat :=
  let z := Intake.Examples.sample t none delta 1200 8
  ⟨debtOf z.p,z.p.suretyPayment.day,courtId z.q,bankId (Events.raw z.bank),
    z.bank.candidate,z.bank.award,z.terms,z.other,z.contract,z.cut,z.day,z.wish,z.comparison,
    z.actor,z.facts,z.closed,z.hearing,z.cash,z.onDay,z.transfer,z.deal,z.difference,
    z.price,z.side,z.damage,z.path,z.attempt,z.second,z.group,z.job,z.exchange,
    (Intake.Desk.input (Intake.strip z) 0).till,z.fin⟩

def db := eventFile policy ⟨17,by decide⟩ true true

def position (n : Nat) : Common.Position String :=
  ⟨Rival.proofAt n,Rival.report n,"доля 600",200⟩

def both (a b : Common.Request String Nat) (i : Bool) := if i then b else a

open Common.Union.Calendar

def bank0 : Bank String := ⟨bankEntry,constant _,constant _⟩
def pay0 : Payment String := ⟨limited,constant _⟩
def fileAt (p : Payment String) (b : Bank String) : Common.Union.Calendar.File String :=
  ⟨[p],[b],db.journal.sales,db.amounts⟩

open Common.Union.Calendar.Court
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open BookPaymentLiabilityTests BookPayments
def cert (t : BookSanctions.Terms String String) : Certified String :=
  fromPayments c h start b rs key "просрочка" d BookReadings.sarbash t
    ⟨constant _,Court.empty,constant _,Court.empty,constant _⟩ (constant _)


open Recovered
def partialRow (v : Voucher String) (hideFlag hideCredit : Bool) : Marked String :=
  (⟨v.ref.key,v.ref.time,v.ref.payee,v.ref.gross,v.ref.scope,
    if hideFlag then none else some v.ref.early,
    if hideCredit then none else some v.ref.credit⟩,v.spans)

def completeTest (a b : BookSanctions.Terms String String) (vs : List (Marked String)) :=
  completions (receipts true) (fun i : Bool => if i then [cert b] else [cert a])
    (fun _ => fileAt pay0 bank0)
    (both (request a (some 17)) (request b (some 17))) [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 1000) vs

def erase (vs : List (Voucher String)) := vs.map fun v => partialRow v true true

def missing (vs : List (Voucher String)) := vs.map fun v =>
  partialRow v (match v.ref.key.2 with | .inl _ => true | _ => false) true

def toggleFirst (vs : List (Voucher String)) := vs.map fun v =>
  if v.ref.key = lotARecord.ref.key then {v with ref := {v.ref with early := true}} else v

run_cmd do
  for vs in [standard,alternate] do
    let got := completeTest policy policy (missing vs)
    unless got.length == 2 && got.contains vs && got.contains (toggleFirst vs) do
      throwError "Не удалось восстановить обе версии"
    let fixed := completeTest policy policy (vs.map fun v => partialRow v false true)
    unless fixed == [vs] do throwError "Потеряны заданные отметки"
  let wrong := {lotBRecord with ref := {lotBRecord.ref with early := false}}
  let amount := {lotBRecord with ref := {lotBRecord.ref with credit := 199}}
  for v in [wrong,amount] do
    let bad := [lotARecord,v,previous,subsequent].map fun x => partialRow x false false
    unless (completeTest policy policy bad).isEmpty do throwError "Принята неверная запись"
  unless (completeTest policy policy (missing swapped)).isEmpty do throwError "Принята перестановка"
  unless (completeTest policy pending (missing standard)).isEmpty do throwError "Скрыт конфликт решений"
  let allMissing := completeTest policy policy (erase standard)
  unless allMissing == completeTest policy policy (missing standard) do
    throwError "Не восстановлены отметки двух получателей"
  let allVersions := alternatives (receipts true) (fun _ : Bool => [cert policy])
    (fun _ => fileAt pay0 bank0) (fun _ => request policy (some 17))
    [false,true] (by intro i; cases i <;> simp)
    (fun _ => position 150) (also ⟨5,3⟩) (fun _ => 1000) [missing standard,missing alternate]
  let q := fun t n => Reading.mk Sales.Timed.OrderAudit.raw.debt ⟨5,t⟩ ⟨200,300⟩ n
  let size := fun qs => (allVersions.filter (fun vs => matchesAll vs qs)).length
  unless size [] == 4 && size [q 2 100] == 2 && size [q 3 0] == 2 &&
      size [q 2 100,q 3 0] == 0 && size [q 2 100,q 3 100] == 2 do
    throwError "Неверная совместимость сумм на двух срезах"
  let test := fun r vs => matchesAll vs [r]
  let bad := diagnose test allVersions [q 2 100,q 1 0,q 3 0,q 2 100]
  unless (bad.map (fun rs => rs.map (fun r => (r.time.withinDay,r.amount)))) ==
      some [(2,100),(3,0)] do throwError "Не выделена несовместимая пара"
  unless (diagnose test allVersions [q 2 100,q 3 100]).isNone do throwError "Ложный конфликт"
  unless (diagnose test [] [q 2 100]).any List.isEmpty do throwError "Нет исходных версий"
  Lean.logInfo "Число версий для пустого, двух одиночных и двух совместных запросов — 4, 2, 2, 0, 2"
  Lean.logInfo "Два допустимых восстановления для каждого распределения. Проверены заданные отметки, суммы и конфликты."
LEAN
