#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactPostingIdentitySuccessionSynchronized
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
namespace ChangeTests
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

open History.Posting.IdentityCheck.Succession
def key0 := (contract,price.id)
def target0 := n.passive.target
def incoming := "новый заказчик"
def fund := "фонд"
def fullBook (seen : Nat) : Snapshot String :=
  ⟨⟨{book with duties := duty bill.contract (account "A") 4 :: book.duties},[],t seen⟩,[],[]⟩

def deal : ClaimTransfer.Proposal String String :=
  {id := "уступка",move := ⟨price.id,price.debtor,price.creditor,fund,t 12 1⟩,
   route := .agreement true true}

def principal (n : Nat) : ClaimTransfer.Principal String :=
  {contract := contract,dueDay := 10,chain := {base := {
    claim := ⟨price.id,price.debtor,price.creditor,.money "рубль",12,true,.ordinary⟩,
    opening := t 1,completeThrough := t 40,proposal := deal,scope := {principal := .amount n}}}}

def agreed (signers : DebtAssumption.Signers) (clause : DebtAssumption.Clause) :
    DebtAssumption.Agreement String String :=
  ⟨⟨contract,price.id,"перевод","1",price.creditor,price.debtor,incoming⟩,
    signers,⟨true,true,true⟩,clause,none⟩

def change (a : DebtAssumption.Agreement String String) : Material String :=
  .debtor a {completeThrough := t 25,assents := a.simultaneous (t 12 1)} 12
def register (m : Material String) : Succession.Register String :=
  fun k => if k = key0 then some m else none

def ask (cut : Moment) (lo size : Nat) (who : Debtors String) (toParty : String) : Demand String :=
  ⟨⟨target0,cut,lo,size⟩,⟨who,toParty⟩⟩
def claimAt (cut : Moment) (lo size : Nat) (toParty : String) :=
  ask cut lo size (.sole price.debtor) toParty

def trial (m : Material String) := examineBook (register m) (fullBook 20)
def joint (m : Material String) :=
  searchAll files watch0 eqs0 [()] [] [] (fullBook 18) (fullBook 20) (register m)

def strict (m : Material String) :=
  fullSearch files watch0 eqs0 [()] [] [] (fullBook 18) (fullBook 20) (register m)
def history (m : Material String) :=
  Succession.timeline files watch0 eqs0 [()] [] [] (fullBook 18) (fullBook 20) (register m)
def identicalBooks (m : Material String) :=
  Succession.compareBooks files watch0 eqs0 [()] [] [] (fullBook 18) (fullBook 20) (register m)
def withCash (time : Moment) (who : String) : Material String :=
  let c := principal 7
  let row : ClaimTransfer.Entry String (ClaimTransfer.Posting String String Setoff.Subject) :=
    ⟨price.id,"ранее уплачено",time,.pay ⟨price.debtor,who,.money "рубль",3,false⟩⟩
  .creditor {c with chain := {c.chain with base := {c.chain.base with payments := [row]}}}

def withPayment := withCash (t 11) price.creditor

run_cmd do
  let before := t 12
  let after := t 12 1
  let m := Material.creditor (principal 7)
  let ca := claimAt after 0 7 fund
  let cb := claimAt after 7 5 price.creditor
  let earlier := claimAt before 0 12 price.creditor
  let .ok true := trial m [earlier,ca,cb] | throwError "Границы долей"
  let .ok false := trial m [claimAt before 0 1 fund] | throwError "Ранняя уступка"
  let .ok false := trial m [claimAt after 6 2 fund] | throwError "Захват остатка"
  let .ok false := trial m [claimAt after 6 2 price.creditor] | throwError "Захват уступленной части"
  let .ok false := trial m [claimAt after 1 0 fund] | throwError "Пустая доля"
  let .ok false := trial m [claimAt (t 17) 0 3 fund] | throwError "Погашенная часть"
  let .error .future := trial m [claimAt (t 21) 3 1 fund] | throwError "Будущая дата"
  let transfer := change (agreed .three .ordinary)
  let old := ask before 0 12 (.sole price.debtor) price.creditor
  let later := ask after 0 12 (.sole incoming) price.creditor
  let .ok true := trial transfer [old,later] | throwError "Замена должника"
  let .ok false := trial (change (agreed .debtors .ordinary)) [later] | throwError "Нет согласия"
  let .ok false := trial (change (agreed .three .solidary)) [later] | throwError "Неверное выбытие"
  let .ok true := trial (change (agreed .three .solidary))
    [ask after 0 12 (.solidary price.debtor incoming) price.creditor] | throwError "Солидарность"
  let .ok true := trial (change (agreed .three .subsidiary))
    [ask after 0 12 (.subsidiary price.debtor incoming) price.creditor] | throwError "Субсидиарность"
  let .ok (_,f :: _) := joint m [earlier] [ca,cb] | throwError "Общая история уступки"
  unless f src == "A" do throwError "Сменился код цены"
  let .ok (_, _ :: _) := joint transfer [old] [later] | throwError "Общая история перевода"
  let .ok (_,[]) := joint m [earlier] [ca,claimAt after 6 2 price.creditor]
    | throwError "Двойное требование на одну единицу"
  unless volume [ca,cb,ca,claimAt after 5 2 fund] key0 after 12 == 12 do
    throwError "Повтор или пересечение увеличили сумму"
  let .ok (some (_, _ :: _)) := strict m [earlier] [ca,cb]
    | throwError "Не прошла сверка полного номинала"
  let slice := claimAt after 3 7 fund
  let .ok true := trial withPayment [slice] | throwError "Сдвиг уступки после платежа"
  let .ok none := strict withPayment [] [slice]
    | throwError "Не обнаружено расхождение на непредъявленной части"
  let .ok (some (_, _ :: _)) := strict withPayment [] [claimAt (t 17) 3 7 fund]
    | throwError "Погашение не подтверждено на позднем срезе"
  let .ok none := history withPayment [] [claimAt (t 17) 3 7 fund]
    | throwError "Поздний срез скрыл преждевременное погашение"
  let .ok (some (_, _ :: _)) := history (withCash (t 16 24) fund) [] [claimAt (t 17) 3 4 fund]
    | throwError "Не совпали синхронные платежи"
  let tailClaim := claimAt (t 19) 3 4 fund
  let late := withCash (t 18) fund
  let .ok (some (_, _ :: _)) := history late [] [tailClaim]
    | throwError "Дополнительное погашение в общей книге"
  let .ok none := identicalBooks late [] [tailClaim] | throwError "Потеряна дата платежа из книги"
  let .ok none := identicalBooks m [] [tailClaim] | throwError "Нет платежа в цепочке"
  let .ok (some (_, _ :: _)) := identicalBooks (withCash (t 16 24) fund) [] [tailClaim]
    | throwError "Совпадающие выписки отклонены"
  let .ok (some (_, _ :: _)) := identicalBooks late [] [ca]
    | throwError "Платежи после среза изменили исход"
  let mut checked := 0
  for lo in [0:12] do
    for hi in [lo+1:13] do
      for owner in [fund,price.creditor] do
        let .ok result := trial m [claimAt after lo (hi-lo) owner]
          | throwError "Не получен ответ"
        let expect := if owner == fund then decide (hi ≤ 7) else decide (lo ≥ 7)
        unless result == expect do throwError "Ошибка на участке {lo}–{hi}"
        checked := checked + 1
  Lean.logInfo m!"Проверено сочетаний интервала и кредитора {checked}"
  Lean.logInfo "Проверены уступка части, момент перехода, выбытие должника и общая история"
end ChangeTests
LEAN
