#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactRefundResult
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


open FiniteConsistency
def dossier : Dossier String Nat :=
  ⟨Unit,receipts true,fun _ => [cert policy],fun _ => fileAt pay0 bank0,
    fun _ => request policy (some 17),[()],by intro i; cases i; simp,
    fun _ => position 150,also ⟨5,3⟩,fun _ => 1000,
    .inr ([standard,alternate].map fun vs => vs.map fun v => partialRow v false false)⟩


open History.Refunds
def debtKey := Sales.Timed.OrderAudit.raw.debt
def refundRow (i j start stop : Nat) : Refund :=
  ⟨debtKey,⟨i,j⟩,⟨5,start⟩,⟨5,stop⟩⟩

def bookAt (j : Bool) : Dossier String Nat :=
  {dossier with evidence := .inr [(if j then Vouchers.alternate else standard).map fun v =>
    partialRow v false false]}

def sampleAt (j : Bool) (t : Nat) : FiniteConsistency.Entry Bool :=
  ⟨j,debtKey,⟨5,t⟩,⟨200,300⟩⟩

def observe (j : Bool) := sampleAt j (if j then 3 else 2)
def expected (n : Nat) : Equation Bool := ⟨⟨0,[observe true]⟩,⟨n,[]⟩⟩

def accepted (rs : List Refund) (n : Nat) :=
  History.Refunds.full rs observe (fun _ : Unit => expected n) bookAt [false,true] [false,true] [()]

def small (n : Nat) := (List.range 5).filter (fun t => (n / 3^t) % 3 != 0)
def bitAt (n t : Nat) := ((n / 3^t) % 3 == 2)
def witnessAt (n t : Nat) : FiniteConsistency.Entry Bool :=
  ⟨bitAt n t,debtKey,⟨5,t⟩,⟨0,1⟩⟩

def byEvents (n : Nat) (rs : List Refund) :=
  (List.range 32).any fun mask =>
    let active := fun t => (mask / 2^t) % 2 == 1
    (small n).all (fun t => active t == bitAt n t) &&
    rs.all (fun r => active r.start.withinDay && !active r.stop.withinDay) &&
    (List.range 4).all fun t => !active t || active (t+1) ||
      rs.any fun r => r.stop.withinDay == t+1

def byPairs (n : Nat) (rs : List Refund) :=
  let keys := tags rs (small n)
  let get := fun (b : Bool) => (fun _ _ _ => if b then 1 else 0 : Recovered.Amounts)
  keys.all fun q => keys.all fun r =>
    compareRows rs (entryFor rs (witnessAt n)) (reports get) q r

run_cmd do
  let days := List.range 5
  let periods := days.bind fun s => (days.filter (fun t => s < t)).map (refundRow 0 1 s)
  let plans := [[]] ++ periods.map (fun x => [x]) ++ (periods.bind fun x =>
    (periods.filter fun y => x.stop.withinDay < y.start.withinDay).map fun y => [x,y])
  let mut count := 0
  for rs in plans do
    for n in List.range 243 do
      unless byEvents n rs == byPairs n rs do throwError "Расхождение на истории {n}"
      count := count + 1
  Lean.logInfo m!"С прямым перебором 32 историй сверено {count} комбинаций"

run_cmd do
  let r := refundRow 200 300 2 3
  unless accepted [r] 0 && !(accepted [] 0) && !(accepted [r] 100) do
    throwError "Неверная связь возврата с остатком"
  unless !(accepted [refundRow 200 299 2 3] 0) && !(accepted [refundRow 200 300 2 4] 0) do
    throwError "Не замечены недостающая единица или поздний возврат"
  unless accepted [r,r] 0 && accepted [refundRow 200 250 2 3,refundRow 250 300 2 3] 0 do
    throwError "Неверная обработка повтора или разбиения"
  unless !(inspectReturns [r,refundRow 250 350 2 4]) && !(inspectReturns [refundRow 200 300 3 2])
      && !(inspectReturns [refundRow 200 200 2 3]) do throwError "Принята неверная история"
  let again := refundRow 200 300 4 5
  let observations := [sampleAt false 2,sampleAt true 3,sampleAt false 4,sampleAt true 5]
  let runTwice := fun rs => History.Refunds.full rs id (fun _ : Unit => expected 0)
    bookAt [false,true] observations [()]
  unless runTwice [r,again] && !(runTwice [r]) do throwError "Потерян второй цикл погашения"
  let first := ChargeTests.returned.receipt
  let second := ChargeTests.immediate.receipt
  unless fromCash first debtKey 200 == [⟨debtKey,⟨200,210⟩,⟨4,0⟩,⟨5,1⟩⟩] &&
      fromCash second debtKey 200 == [⟨debtKey,⟨200,210⟩,⟨4,0⟩,⟨4,1⟩⟩] do
    throwError "Не совпали возвраты депозитов"
  let held := BookCashClaimantsTests.lodged BookCashClaimantsTests.held (by rfl)
  let collected := BookCashClaimantsTests.lodged BookCashClaimantsTests.collect (by rfl)
  unless (fromCash held debtKey 0).isEmpty && (fromCash collected debtKey 0).isEmpty do
    throwError "Возврат без выдачи должнику"
  let refs := fun _ : Source bookAt => "второй договор"
  let eqs := fun _ : Unit => expected 0
  let auditAll := fun a => History.Refunds.verify bookAt refs a eqs [false,true] [false,true] [()]
  unless !(auditAll observe) do throwError "Возврат по второму договору изменил первый долг"
  unless auditAll (fun j => sampleAt j 1) do throwError "Ошибка сверки двух договоров"
  let later := allocation debtKey ChargeTests.returned 4
  let now := allocation debtKey ChargeTests.immediate 4
  unless later.value && !now.value && later.part == now.part && later.part == ⟨90,100⟩ do
    throwError "Не совпала часть цены на день внесения"
  Lean.logInfo "Проверены частичные и повторные возвраты, даты, документы и четыре состояния депозита."
LEAN
