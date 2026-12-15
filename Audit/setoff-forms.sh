#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactPostingCross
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
namespace RevisionTests
open Obligations
open Setoff Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)

private def price : Security.Installments String String :=
  ⟨"оплата работ","заказчик","подрядчик",1,12,[⟨10,12⟩],by decide,[⟨16,3⟩]⟩
private def advance : Security.Installments String String :=
  ⟨"возврат аванса","подрядчик","заказчик",2,7,[⟨14,7⟩],by decide,[]⟩
private def duty (contract : String) (d : Security.Installments String String) (late : Nat) : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments contract "просрочка" d late (t 40)},true⟩
private def contract := "договор подряда"
private def counter := "другой договор"
private def book : Discharge.Book String String := {duties := [duty contract price 11,duty counter advance 15]}
private def n : Setoff.Notice String := {
  id := "заявление заказчика",active := Setoff.Claim.ofInstallments counter "рубль" advance,
  passive := Setoff.Claim.ofInstallments contract "рубль" price,declarant := price.debtor,recipient := price.creditor,
  delivery := .received 18}
private def position (ns : List (Setoff.Notice String)) (cut asOf : Moment) (b := book) := do
  let r ← evaluate b ns asOf
  let active ← r.book.remaining n.active.target cut asOf
  let passive ← r.book.remaining n.passive.target cut asOf
  return (active,passive,r.applied n.id)
private def atDay (x : Setoff.Notice String) (day seen : Nat) := position [x] (t day 24) (t seen 24)
private def early := {n with delivery := .deemedDelivered 8}
private def paidActive : Discharge.Book String String := {book with duties := [
  duty contract price 11,duty counter {advance with payments := [⟨17,5⟩]} 15]}


open History.Posting
def snapshot (x : Setoff.Notice String) (day : Nat) : InputBook String := ⟨book,[x],t day⟩
def checks (z : InputBook String) (xs : List (Row String)) (ps : List (Probe String)) :=
  History.Posting.review (fun _ : Unit => dossier) (fun _ => "отдельная цена")
   (fun _ : Empty => (⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩ : FiniteConsistency.Entry Unit))
   (fun _ : Empty => (⟨⟨0,[]⟩,⟨0,[]⟩⟩ : Equation Unit)) [()] [] [] z xs ps

def completeBook (z : InputBook String) (xs : List (Row String)) (ps : List (History.Posting.Span String)) :=
  History.Posting.ledger (fun _ : Unit => dossier) (fun _ => "отдельная цена")
   (fun _ : Empty => (⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩ : FiniteConsistency.Entry Unit))
   (fun _ : Empty => (⟨⟨0,[]⟩,⟨0,[]⟩⟩ : Equation Unit)) [()] [] [] z xs ps

private def related (name : String) : Security.Installments String String :=
  ⟨name,"заказчик","подрядчик",1,100,[⟨3,100⟩],by decide,[]⟩
private def crossCheck (name : String) (day : Nat) :=
  let d := related name
  let z : InputBook String := ⟨{duties := [duty "второй заказ" d 4]},[],t 20⟩
  let target := (Setoff.Claim.ofInstallments "второй заказ" "рубль" d).target
  completeBook z [] [⟨target,t day 1,90,10⟩]

def revision := History.Posting.fullReview (fun _ : Unit => dossier) (fun _ => "отдельная цена")
   (fun _ : Empty => (⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩ : FiniteConsistency.Entry Unit))
   (fun _ : Empty => (⟨⟨0,[]⟩,⟨0,[]⟩⟩ : Equation Unit)) [()] [] []

def fullCross := History.Posting.cross (fun _ : Unit => dossier) (fun _ => "отдельная цена")
   (fun _ : Empty => (⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩ : FiniteConsistency.Entry Unit))
   (fun _ : Empty => (⟨⟨0,[]⟩,⟨0,[]⟩⟩ : Equation Unit)) [()] [] []

def sharedRows := History.Posting.together (fun _ : Unit => dossier) (fun _ => "отдельная цена")
   (fun _ : Unit => (⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩ : FiniteConsistency.Entry Unit))
   (fun _ : Empty => (⟨⟨0,[]⟩,⟨0,[]⟩⟩ : Equation Unit)) [()] [()] []


run_cmd do
  let pinAt := fun v => ([⟨Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩,v⟩] :
    List History.Refunds.Stamp)
  unless sharedRows (pinAt true) (pinAt true) && sharedRows (pinAt false) (pinAt false) &&
      !(sharedRows (pinAt true) (pinAt false)) do
    throwError "Заменили расшифровку квитанции между версиями"
  let .ok false := crossCheck "отдельная цена" 4 | throwError "Противоречие с депозитом"
  let .ok true := crossCheck "другое требование" 4 | throwError "Смешение долгов"
  let .ok true := crossCheck "отдельная цена" 5 | throwError "Возврат депозита"
  let .ok r := evaluate book [n] (t 18) | throwError "Исходный зачёт"
  let deniedN := {n with validDeclaration := .decided false (t 19)}
  let old := snapshot n 18
  let newer : InputBook String := ⟨{book with records := r.book.records},[deniedN],t 20⟩
  let ps : List (Probe String) := [⟨n.active.target,t 13,0⟩,⟨n.active.target,t 14,0⟩,
    ⟨n.passive.target,t 18,10⟩,⟨n.passive.target,t 18,0⟩]
  let allParts : List (History.Posting.Span String) :=
    [⟨n.active.target,t 13,0,7⟩,⟨n.passive.target,t 13,0,12⟩,
     ⟨n.active.target,t 14,0,7⟩,⟨n.passive.target,t 14,0,12⟩,
     ⟨n.active.target,t 18,0,7⟩,⟨n.passive.target,t 18,0,12⟩,⟨n.passive.target,t 18,2,8⟩]
  let before : Snapshot String := ⟨old,r.book.records,allParts⟩
  let after : Snapshot String := ⟨newer,[],allParts⟩
  let .ok false := exhaustive before after [⟨n.id,t 18,-7,-7⟩] | throwError "Пропуск даты"
  let .ok (result,true) := fullCross {before with spans := []} {after with spans := []}
    | throwError "Обе части по обеим версиям"
  unless lookupChange result n.id (t 14) == (-7,-7) do throwError "Ошибка сводного отчёта"
  let .ok xs := generate before after | throwError "Построение поправок"
  unless lookupChange xs n.id (t 13) == (0,0) && lookupChange xs n.id (t 14) == (-7,-7) &&
      lookupChange xs n.id (t 50) == (-7,-7) && lookupChange xs "иное" (t 20) == (0,0) do
    throwError "Поправки на произвольную дату"
  let .ok bothVersions := generate before before | throwError "Две одинаковые версии"
  unless bothVersions.length == 1 && lookupChange bothVersions n.id (t 18) == (0,0) do
    throwError "Повтор строки или ненулевая разность"
  let .ok true := revision before after xs
    | throwError "Пересчёт по одной расшифровке"
  let .ok false := revision after before [⟨n.id,t 14,7,7⟩]
    | throwError "Обратный порядок документов"
  let .ok true := completeBook old r.book.records allParts | throwError "Исходный баланс"
  let .ok true := completeBook newer [] allParts | throwError "Исправленный баланс"
  let .error _ := completeBook old r.book.records [⟨n.active.target,t 18,0,8⟩]
    | throwError "Выход за границу"
  let .ok true := checks old r.book.records ps | throwError "Общая история"
  let .ok true := checks newer [] ps | throwError "Снятие обеих записей"
  let .ok false := checks newer r.book.records ps | throwError "Старые проводки"
  let a :: b :: rest := r.book.records | throwError "Нет пары"
  let .ok false := checks old (a :: rest) ps | throwError "Нет второй записи"
  let .ok false := checks old (a :: {b with extent := .part ⟨0,6⟩} :: rest) ps
    | throwError "Искажение второй записи"
  let .ok true := reconcile old newer [⟨n.id,t 13,0,0⟩,⟨n.id,t 14,-7,-7⟩]
    | throwError "Изменение с даты действия"
  let .ok false := reconcile old newer [⟨n.id,t 18,-7,0⟩] | throwError "Односторонняя поправка"
  let .ok false := reconcile old newer [⟨n.id,t 18,-6,-6⟩] | throwError "Ошибка на обеих сторонах"
  let .ok true := reconcile old ⟨paidActive,[n],t 20⟩ [⟨n.id,t 18,-5,-5⟩]
    | throwError "Промежуточный платёж"
  let .ok true := reconcile (snapshot n 17) old [⟨n.id,t 14,7,7⟩] | throwError "До доставки"
  let .ok true := reconcile old ⟨book,[n,n],t 20⟩ [⟨n.id,t 18,0,0⟩] | throwError "Повтор"
  let .error (.conflictingEntry _) := reconcile old ⟨book,[n,{n with limit := some 3}],t 20⟩ []
    | throwError "Конфликт версий"
  let .ok (0,5,7) := atDay n 14 18 | throwError "Исходные остатки"
  let .ok (0,2,7) := atDay n 18 18 | throwError "Остатки с платежом"
  let .ok (7,12,0) := position [deniedN] (t 14) (t 20) newer.book | throwError "Пересчёт"
  let .ok (7,9,0) := position [deniedN] (t 18) (t 20) newer.book | throwError "Потерян платёж"
  let .error _ := reconcile old (snapshot deniedN 18) [] | throwError "Будущее решение"
  for cap in [1:10] do
    let x := {n with limit := some cap}
    let z := snapshot x 20
    let delta := (min cap 7 : Nat)
    let .ok true := reconcile old z [⟨n.id,t 14,(delta : Int)-7,(delta : Int)-7⟩]
      | throwError "Предел зачёта {cap}"
    for day in [12:21] do
      let .ok (u,v,w) := atDay x day 20 | throwError "Ошибка расчёта"
      let expected := if day < 14 then 0 else delta
      unless u + expected == 7 && v + expected + (if day < 16 then 0 else 3) == 12 && w == delta do
        throwError "Остатки при пределе {cap} на день {day}"
end RevisionTests
LEAN
