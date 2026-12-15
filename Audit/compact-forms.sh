#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactOnce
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

def term (i : Nat) : FiniteConsistency.Entry Nat :=
  ⟨i,Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩
def balance (i j : Nat) : Equation Nat := ⟨⟨0,[term i,term j]⟩,⟨100,[]⟩⟩

run_cmd do
  let opts := outcomes dossier
  unless opts.length == 2 do throwError "Ожидались два исхода"
  let test := FiniteConsistency.run (fun _ : Nat => opts) (fun _ _ _ => 0) depends FiniteConsistency.check
  let a := balance 0 1
  let b := balance 1 2
  let c := balance 2 0
  for qs in [[],[a],[b],[c],[a,b],[a,c],[b,c],[b,a,a,b]] do
    unless test [] qs do throwError "Отвергнута совместимая выборка"
  unless !(test [] [a,b,c]) && test [] [a,b,balance 2 3,balance 3 0] do
    throwError "Ошибка совместной проверки цикла"
  let empty := {dossier with evidence := .inr []}
  unless !(FiniteConsistency.inspect (fun _ : Nat => empty) depends FiniteConsistency.check [0] []) do
    throwError "Пропущено дело без допустимых исходов"
  unless !(FiniteConsistency.inspect (fun _ : Nat => dossier) depends FiniteConsistency.check [] [a,b,c]) do
    throwError "Не найдены дела, названные только в условиях"
  let fixed := fun (vs : List (Voucher String)) => {dossier with evidence := .inr [vs.map fun v => partialRow v false false]}
  let books := fun j : Bool => if j then fixed alternate else fixed standard
  let query := fun j t lo hi => (⟨j,Sales.Timed.OrderAudit.raw.debt,⟨5,t⟩,⟨lo,hi⟩⟩ :
    FiniteConsistency.Entry Bool)
  let pair := fun a b => FiniteConsistency.inspect books (History.ends id) (History.testPair id)
    [] [(a,b),(b,a)]
  let one := query false 2 200 300
  unless !(pair one (query true 3 299 400)) && pair one (query true 3 300 400) &&
      !(pair one (query true 2 200 300)) && pair one (query true 1 200 300) do
    throwError "Не совпала проверка пересечений или времени"
  let both := fun j : Bool => if j then dossier else fixed standard
  unless FiniteConsistency.inspect both (History.ends id) (History.testPair id) []
      [(one,query true 3 200 300)] do throwError "Потерян совместимый вариант"
  let watch := fun b => query b (if b then 3 else 2) 200 300
  let eqs := fun n : Nat => (⟨⟨0,[watch true]⟩,⟨n,[]⟩⟩ : Equation Bool)
  let together := FiniteConsistency.inspect both (History.inputs watch eqs) (History.test watch eqs) []
  let sharedTime : History.Task Bool Nat := .inl (false,true)
  unless together [sharedTime] && together [.inr 0] && !(together [sharedTime,.inr 0]) &&
      together [.inr 100,sharedTime] do throwError "Уравнение и история выбрали разные версии"
  let allChecks := fun n => History.once watch (fun _ : Unit => eqs n) both
    [false,true] [false,true] [()]
  unless !(allChecks 0) && allChecks 100 do throwError "Ошибочный итог полной сверки"
  Lean.logInfo "Уравнение и хронология приняты по отдельности. Несовместная комбинация отклонена."
  Lean.logInfo "Проверены пересечение в одну единицу, смежные доли, совпадение дат и выбор версии."
  Lean.logInfo "Все пары совместимы. Цикл из трёх дел отклонён, цикл из четырёх принят."

LEAN
