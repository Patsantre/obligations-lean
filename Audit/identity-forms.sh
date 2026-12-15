#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactPostingIdentityExistence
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

open History.Posting.IdentityCheck History.Refunds

def files (_ : Unit) := dossier
def src : Source files := ⟨(),()⟩
instance : DecidableEq (Source files) := fun x y => isTrue (by
  rcases x with ⟨⟨⟩,i⟩
  rcases y with ⟨⟨⟩,j⟩
  change Unit at i j
  cases i; cases j; rfl)

def bill := (request policy (some 17)).second
def account (name : String) : Security.Installments String String :=
  ⟨name,bill.buyer,bill.seller,1,100,[⟨3,100⟩],by decide,[]⟩
def dataAt (xs : List (Security.Installments String String)) (day : Nat)
    (ps : List (History.Posting.Span String) := []) : Snapshot String :=
  ⟨⟨{duties := xs.map fun x => duty bill.contract x 4},[],t day⟩,[],ps⟩

def watch0 (_ : Empty) : FiniteConsistency.Entry Unit :=
  ⟨(),Sales.Timed.OrderAudit.raw.debt,⟨5,2⟩,⟨200,300⟩⟩
def eqs0 (_ : Empty) : Equation Unit := ⟨⟨0,[]⟩,⟨0,[]⟩⟩
def test := IdentityCheck.resolve files watch0 eqs0 [()] [] []
def explain := IdentityCheck.assess files watch0 eqs0 [()] [] []
def valid := IdentityCheck.consistent files watch0 eqs0 [()] [] []

run_cmd do
  let a := account "A"
  let b := account "B"
  let other := {a with creditor := "иной кредитор"}
  let swap := {a with creditor := a.debtor,debtor := a.creditor}
  let first := dataAt [a] 18
  let second := dataAt [a] 20
  unless valid first second do throwError "Ключи документов"
  let .ok (_, .unique f) := test first second | throwError "Не найдена однозначная связь"
  unless f src == "A" do throwError "Неверная связь"
  unless !(valid first (dataAt [other] 20)) && !(valid first (dataAt [swap] 20)) do
    throwError "Подмена стороны"
  let .ok (_, .none) := test first (dataAt [other] 20) | throwError "Подмена кредитора"
  let .ok (_, .none) := test (dataAt [other] 18) (dataAt [other] 20)
    | throwError "Чужая цена"
  let .ok (_, .ambiguous f g) := test (dataAt [a,b] 18) (dataAt [a,b] 20)
    | throwError "Потерян второй вариант"
  unless f src != g src do throwError "Повтор вместо альтернативы"
  let target := (Setoff.Claim.ofInstallments bill.contract "рубль" a).target
  let checkA := dataAt [a,b] 20 [⟨target,t 4 1,90,10⟩]
  let .ok (_, .unique h) := test (dataAt [a,b] 18) checkA | throwError "Не учтён депозит"
  unless h src == "B" do throwError "Принята несовместимая привязка"
  let changed : Security.Installments String String :=
    ⟨"A",bill.buyer,bill.seller,1,101,[⟨3,101⟩],by decide,[]⟩
  unless !(valid first (dataAt [changed] 20)) do throwError "Подмена цены"
  let .ok (_, .none) := test (dataAt [changed] 18) (dataAt [changed] 20)
    | throwError "Совпали только стороны"
  let counterDuty := {advance with debtor := bill.seller,creditor := bill.buyer}
  let source : Discharge.Book String String :=
    {duties := [duty bill.contract a 4,duty counter counterDuty 15]}
  let decl := {n with
    active := Setoff.Claim.ofInstallments counter "рубль" counterDuty,
    passive := Setoff.Claim.ofInstallments bill.contract "рубль" a,
    declarant := bill.buyer,recipient := bill.seller}
  let .ok r := Setoff.evaluate source [decl] (t 18) | throwError "Проводка по цене"
  unless r.applied decl.id == 7 do throwError "Пустая проводка"
  let before : Snapshot String := ⟨⟨source,[decl],t 18⟩,r.book.records,[]⟩
  let withdrawn := {decl with validDeclaration := .decided false (t 19)}
  let after : Snapshot String := ⟨⟨{source with records := r.book.records},[withdrawn],t 20⟩,[],[]⟩
  let .ok (updates,.unique assignedId) := test before after | throwError "Не удалось связать документы"
  unless assignedId src == "A" && lookupChange updates decl.id (t 14) == (-7,-7) do
    throwError "Связь или поправка изменилась"
  let .ok (_, .none) := test {before with records := []} after
    | throwError "Потерянная строка принята после поиска"
  let .error (.conflictingEntry _) := test {before with input := {before.input with declarations := [decl,{decl with limit := some 3}]}} after
    | throwError "Потеряна ошибка книги"
  let .ok (.index .collision) := explain first (dataAt [swap] 20) | throwError "Конфликт сторон"
  let .ok .noPrice := explain (dataAt [other] 18) (dataAt [other] 20)
    | throwError "Нет подходящей цены"
  let wrongTarget := {target with debtor := "посторонний"}
  let .ok (.index .disagreement) := explain first (dataAt [a] 20 [⟨wrongTarget,t 4,0,1⟩])
    | throwError "Неверная сторона в запросе"
  let missing := {target with duty := "неизвестный долг"}
  let .ok (.index .missing) := explain first (dataAt [a] 20 [⟨missing,t 4,0,1⟩])
    | throwError "Нет исходного требования"
  let .ok (.calculated _ .none) := explain first (dataAt [a] 20 [⟨target,t 4 1,90,10⟩])
    | throwError "Конфликт с депозитом"
  let .ok (.calculated _ (.unique onlyId)) := explain before after
    | throwError "Нет решения при правильных документах"
  unless onlyId src == "A" do throwError "Неверный код"
  Lean.logInfo "Проверены роли сторон, номинал, неоднозначность, отсев по депозиту и пересчёт по одной цене"
end RevisionTests
LEAN
