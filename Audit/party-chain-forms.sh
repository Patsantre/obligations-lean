#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
"${LAKE:-lake}" env lean --stdin <<'LEAN'
import Lean.Elab.Command
import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossStrictBound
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


abbrev Doc := Succession.Path.Deed String
def evidence (ds : List Doc) : Material String :=
  .sequence ⟨⟨target0,12⟩,.ordinary,ds⟩
def saleOf (debtor seller buyer : String) (when : Moment) (lo hi : Nat) : Doc :=
  .assign contract {
    id := buyer,move := ⟨price.id,debtor,seller,buyer,when⟩,
    route := .agreement true true} {} ⟨lo,hi⟩

def replaceBy (owner : String) (day : Moment) (lo hi : Nat)
    (signers := DebtAssumption.Signers.three) (delay : Option Moment := none) : Doc :=
  let a := agreed signers .ordinary
  let b := {a with ref := {a.ref with creditor := owner},notBefore := delay}
  .assume b {completeThrough := t 25,assents := b.simultaneous day} (delay.getD day) ⟨lo,hi⟩

def strict (ds : List Doc) :=
  Succession.Path.resolve files watch0 eqs0 [()] [] [] (fullBook 18) (fullBook 20) (register (evidence ds))

def retain (clause : DebtAssumption.Clause) : Doc :=
  let a := agreed .three clause
  .assume a {completeThrough := t 25,assents := a.simultaneous (t 11)} (t 11) ⟨0,12⟩

def pairSale (mode : Succession.Path.Liability) (seller buyer : String)
    (day lo hi : Nat) : Succession.Path.JointSale String :=
  let p := fun debtor => {deal with id := buyer,move := ⟨price.id,debtor,seller,buyer,t day⟩,consent := some ⟨buyer,debtor,buyer,t day⟩}
  ⟨contract,mode,p price.debtor,p incoming,{absentStatutoryConsent := some .noTransfer},⟨lo,hi⟩⟩

def sub (mode : Succession.Path.Liability) (seat : Succession.Path.Seat)
    (old next keep creditor : String) (day lo hi : Nat) (clause := DebtAssumption.Clause.ordinary)
    (signers := DebtAssumption.Signers.three) : Doc :=
  let a := agreed signers clause
  let b := {a with ref := {a.ref with original := old,incoming := next,creditor := creditor}}
  .substitute ⟨mode,seat,keep⟩ b {completeThrough := t 25,assents := b.simultaneous (t day)}
    (t day) ⟨lo,hi⟩

def resell (mode : Succession.Path.Liability) (x y : String) : Doc :=
  let j := pairSale mode price.creditor fund 14 3 7
  let p := fun debtor => {deal with move := ⟨price.id,debtor,price.creditor,fund,t 14⟩}
  .jointSale {j with original := p x,incoming := p y,terms := {}}

def resizedBook (n : Nat) : Snapshot String :=
  let d : Security.Installments String String :=
    ⟨price.id,price.debtor,price.creditor,1,n,[⟨10,n⟩],by simp,[⟨16,3⟩]⟩
  ⟨⟨{duties := [duty contract d 11,duty counter advance 15]},[],t 20⟩,[],[]⟩

def revisedBook (n : Nat) (day := 20) : Snapshot String :=
  let z := resizedBook n
  let b := z.input.book
  ⟨⟨{b with duties := duty bill.contract (account "A") 4 :: b.duties},[],t day⟩,[],[]⟩

def revise (z w : Snapshot String) (ds : List Doc) (plan : Succession.Path.Revision.Plan) :=
  Succession.Path.Revision.resolve files watch0 eqs0 [()] [] [] z w (register (evidence ds)) plan

def twoChanges (amount refund : Nat) (extra := false) (bad := false) : Snapshot String :=
  let a : Security.Installments String String :=
    ⟨advance.id,advance.debtor,advance.creditor,2,refund,[⟨14,refund⟩],by simp,[]⟩
  let p : Security.Installments String String :=
    ⟨price.id,if bad then "иной" else price.debtor,price.creditor,1,amount,
      [⟨10,amount⟩],by simp,[⟨16,3⟩]⟩
  let rest := if extra then [duty bill.contract (account "B") 4] else []
  let b := [duty bill.contract (account "A") 4,duty counter a 15,duty contract p 11] ++ rest
  ⟨⟨{duties := b},[],t 20⟩,[],[]⟩

def key1 := (counter,advance.id)
def doubleReg (ds : List Doc) : Succession.Register String :=
  fun k => if k = key1 then some (.sequence ⟨⟨n.active.target,7⟩,.ordinary,[]⟩)
    else register (evidence ds) k

def archive (z w : Snapshot String) (docs : List Doc) :=
  Succession.Path.Revision.Archive.evaluate files watch0 eqs0 [()] [] [] z w (fun _ => .ordinary) docs

abbrev ScopeRow := Succession.Path.Revision.Archive.Gap.Entry String
def scopes (w : Snapshot String) (rows : List ScopeRow) :=
  Succession.Path.Revision.Archive.Gap.decideScopes files watch0 eqs0 [()] [] []
    (fullBook 18) w (fun _ => .ordinary) rows

abbrev BundleRow := Succession.Path.Revision.Archive.Gap.Bundle.Row String
def scattered (rows : List BundleRow) :=
  Succession.Path.Revision.Archive.Gap.Bundle.decideScopes files watch0 eqs0 [()] [] []
    (revisedBook 4 18) (revisedBook 4 20) (fun _ => .ordinary) rows

namespace Hypotheses
open Succession.Path.Revision.Archive.Gap.Bundle.Missing

def review (known : List BundleRow) (guesses : List (List BundleRow)) :=
  assess files watch0 eqs0 [()] [] [] (revisedBook 4 18) (revisedBook 4 20)
    (fun _ => .ordinary) known guesses

set_option maxHeartbeats 16000000 in
run_cmd do
  let direct : BundleRow := .single (.fixed (saleOf price.debtor price.creditor "банк" (t 13) 0 2))
  let one : BundleRow := .single (.fixed (saleOf price.debtor price.creditor fund (t 12) 0 2))
  let two : BundleRow := .single (.fixed (saleOf price.debtor fund "банк" (t 13) 0 2))
  let third : BundleRow := .single (.fixed (replaceBy "банк" (t 14) 0 2))
  let q := claimAt (t 11) 0 2 price.creditor
  let p := claimAt (t 15) 0 2 "банк"
  let goal := ask (t 15) 0 2 (.sole incoming) "банк"
  let some foundWays := review [] [[direct],[one],[two]] [q,p] []
    | throwError "Не удалось проверить гипотезы"
  unless foundWays.minima.length == 2 && foundWays.minima.contains [true,false,false] &&
      foundWays.minima.contains [false,true,true] && foundWays.required.isEmpty &&
      !foundWays.sufficient do throwError "Утрата более длинной альтернативы"
  let some chainReport := review [one] [[two],[third]] [q,goal] []
    | throwError "Не удалось проверить цепочку"
  unless chainReport.required == [0,1] && chainReport.minima == [[true,true]] do
    throwError "Необходимые гипотезы"
  let some baseReport := review [direct] [[third]] [q,p] []
    | throwError "Известных документов достаточно"
  unless baseReport.sufficient && baseReport.minima == [[false]] && baseReport.required.isEmpty do
    throwError "Ложный пробел"
  let some badCase := review [one,one] [[two]] [q,p] []
    | throwError "Скрыта ошибка известных сведений"
  unless badCase.alternatives.isEmpty && badCase.required.isEmpty do
    throwError "Нельзя заменять подтверждённый документ гипотезой"
  let later := saleOf price.debtor price.creditor "банк" (t 21) 0 1
  let none := review [] [[.single (.partialScope later (some 1) none)]] [] []
    | throwError "Пропущена граница будущего перехода"
  let hits := canExplain (revisedBook 4 18) (revisedBook 4 20) (fun _ => .ordinary) (t 18) q goal
  unless hits .creditor 0 direct && !hits .creditor 0 one && hits .debtors 0 third &&
      !hits .debtors 0 direct && !hits .creditor 2 direct do throwError "Не тот переход"
  let wrong : BundleRow := .single (.fixed (saleOf price.debtor price.creditor "банк" (t 11) 0 2))
  unless !hits .creditor 0 wrong do throwError "Левая граница даты включена"
  let scanCase := fun known => scan (revisedBook 4 18) (revisedBook 4 20)
    (fun _ => .ordinary) known (t 18) [goal,q]
  unless (scanCase []).length == 4 && (scanCase [direct]).length == 2 &&
      (scanCase [direct,third]).isEmpty do throwError "Пробелы по двум сторонам и двум единицам"
  let flexible : BundleRow := .single (.partialScope (saleOf price.debtor price.creditor "банк" (t 15) 0 0) (some 1) none)
  unless (scanCase [flexible]).length == 2 do throwError "Не учтены возможные границы"
  let earlyBook := revisedBook 4 18
  let laterBook := revisedBook 6 20
  let ordinary := fun (_ : DebtId) => ClaimTransfer.Character.ordinary
  let compare := fun a b rows => Cross.both a b earlyBook laterBook ordinary rows
  let forward := compare [q] [goal] []
  let reverse := compare [goal] [q] []
  unless forward.length == 4 && forward.all Prod.fst && reverse.length == 4 &&
      reverse.all (fun r => !r.1) do throwError "Перепутаны даты требования и наблюдения"
  unless (compare [q] [goal] [direct]).length == 2 &&
      (compare [q] [goal] [direct,third]).isEmpty do throwError "Расхождения между книгами"
  let edge : BundleRow := .single (.fixed (saleOf price.debtor price.creditor "банк" (t 15) 0 2))
  unless (compare [q] [p] [edge]).isEmpty && (compare [q] [p] [wrong]).length == 2 do
    throwError "Границы промежутка"
  let priorBank := claimAt (t 11) 0 2 "банк"
  unless (compare [q] [priorBank] [wrong]).length == 4 do
    throwError "Два кредитора на одну дату"
  let changedDebtor := ask (t 11) 0 2 (.sole incoming) price.creditor
  let clashes := fun b d => Cross.conflicts earlyBook b ordinary [q] [d]
  unless (clashes laterBook priorBank).length == 2 &&
      (clashes earlyBook changedDebtor).length == 2 &&
      (clashes laterBook changedDebtor).length == 2 && (clashes laterBook p).isEmpty &&
      (clashes laterBook (claimAt (t 11) 2 2 "банк")).isEmpty do
    throwError "Неверно определена несовместимость независимо от документов"
  let screened := Cross.review files watch0 eqs0 [()] [] [] earlyBook laterBook ordinary
  let some keptReport := screened [] [[direct],[one],[two]] [q] [p]
    | throwError "Отбор объяснений"
  unless keptReport.alternatives == foundWays.alternatives && keptReport.minima == foundWays.minima do
    throwError "Потеря альтернатив при сравнении двух книг"
  let some reverseReport := screened [direct] [[third]] [goal] [q]
    | throwError "Обратный порядок дат"
  unless reverseReport.required == [0] do throwError "Потерян обязательный перевод"
  let some conflictReport := screened [] [[wrong],[direct]] [q] [priorBank]
    | throwError "Не удалось проверить одновременные требования"
  unless conflictReport.alternatives.isEmpty do throwError "Несовместимые требования приняты"
  let unusable := Cross.screen earlyBook laterBook ordinary [] [[one],[two]] [q] [p] [false,true]
  unless unusable do throwError "Необходимое условие стало достаточным"
  let some impossibleChain := screened [] [[two]] [q] [p]
    | throwError "Проверка цепочки"
  unless impossibleChain.alternatives.isEmpty do throwError "Принята уступка без права у цедента"
  Lean.logInfo "Сравнение версий, обратный порядок дат, границы, пересмотр суммы и неполная цепочка"
  Lean.logInfo "Пропуски, две несравнимые цепочки, обязательные гипотезы и противоречивые документы"

set_option maxHeartbeats 16000000 in
run_cmd do
  let direct : BundleRow := .single (.fixed (saleOf price.debtor price.creditor "банк" (t 13) 0 2))
  let q := claimAt (t 11) 0 2 price.creditor
  let p := claimAt (t 15) 0 2 "банк"
  let priorBank := claimAt (t 11) 0 2 "банк"
  let test := Cross.triage files watch0 eqs0 [()] [] [] (revisedBook 4 18) (revisedBook 6 20)
    (fun _ => .ordinary) []
  let guesses := List.replicate 40 [direct]
  let changed := ask (t 11) 0 2 (.sole incoming) price.creditor
  for pair in [([q],[priorBank]),([q,priorBank],[]),([],[priorBank,q]),([q],[changed]),([changed],[q])] do
    let some rep := test pair.1 pair.2 guesses | throwError "Неполные данные"
    unless rep.alternatives.isEmpty && rep.minima.isEmpty && rep.required.isEmpty && !rep.sufficient do
      throwError "Коллизия"
  let huge := 1000000000000
  let wide := claimAt (t 11) 0 huge price.creditor
  let overlap := ask (t 11) (huge-1) 3 (.sole incoming) price.creditor
  let adjacent := ask (t 11) huge 3 (.sole incoming) price.creditor
  let checkWide := Cross.compatiblePair (revisedBook 4 18) (revisedBook 6 20) (fun _ => .ordinary)
  unless !checkWide [wide] [overlap] && !checkWide [overlap] [wide] &&
      checkWide [wide] [adjacent] && checkWide [wide] [claimAt (t 11) 2 0 "банк"] do
    throwError "Неверная граница при большом диапазоне"
  let some wideReport := test [wide] [overlap] guesses | throwError "Нет результата"
  unless wideReport.alternatives.isEmpty do throwError "Принята общая единица с разными должниками"
  let unknown := saleOf price.debtor price.creditor "банк" (t 21) 0 1
  let none := test [q] [priorBank] [[.single (.partialScope unknown (some 1) none)]]
    | throwError "Изменён приоритет нехватки сведений"
  let some possibleReport := test [q] [p] [[direct]] | throwError "Пропуск"
  unless possibleReport.required == [0] do throwError "Потеря решения"
  Lean.logInfo "40 групп, пять конфликтов, приоритет неполноты и положительный контроль"
set_option maxHeartbeats 3000000 in
run_cmd do
  let a := agreed .creditorAndIncoming .release
  let msg : DebtAssumption.Message String String :=
    ⟨a.ref,.declineRelease,a.ref.original,a.ref.creditor,t 12,.received (t 13),t 19⟩
  let judge := fun ms seen => a.decide
    {completeThrough := t 25,assents := a.simultaneous (t 11),messages := ms} (t 13) (t seen)
  let .error .delivery := judge [msg] 18 | throwError "Преждевременный вывод об отсутствии отказа"
  let .ok late := judge [msg] 20 | throwError "Не учтено подтверждение доставки"
  unless late.mode == .solidary && late.releaseDeclined do throwError "Пропущен отказ от освобождения"
  let first := {msg with delivery := .deemed (t 12), provedOn := t 14}
  let missed := {msg with delivery := .notDelivered, provedOn := t 17}
  for day in [18,20] do
    for ms in [[first,msg],[msg,first],[first,first]] do
      let .ok pairResult := judge ms day | throwError "Пропущено подтверждённое возражение"
      unless pairResult.mode == .solidary do throwError "Неустойчивый состав должников"
    for ms in [[],[missed],[{msg with sent := t 14}]] do
      let .ok solo := judge ms day | throwError "Не подтверждено освобождение"
      unless solo.mode == .replacement do throwError "Ложное возражение"
  Lean.logInfo "Отказ от освобождения, две даты проверки, порядок сообщений и неустановленная доставка"
set_option maxHeartbeats 3000000 in
run_cmd do
  let before := claimAt (t 11) 0 2 price.creditor
  let q := claimAt (t 15) 0 2 "банк"
  let p := claimAt (t 15) 1 3 "банк"
  let bad := ask (t 15) 1 1 (.sole incoming) "банк"
  let deed := saleOf price.debtor price.creditor "банк" (t 13) 0 4
  let edition := fun (n day : Nat) claims =>
    Cross.Edition.mk (revisedBook n day) claims [deed] (fun _ => .ordinary)
  let versions := fun r (i : Fin 3) =>
    if i == 0 then edition 4 18 [before,q]
    else if i == 1 then edition 6 19 [p] else edition 5 20 [r]
  for order in [[0,1,2],[2,1,0,1],[1,1,0,2]] do
    unless Cross.compatible (versions q) order && !Cross.compatible (versions bad) order do
      throwError "Проверка всех срезов"
    let readAt := Cross.query (versions q) order
    let .ok (some earlyRoles) := readAt (Cross.point before 1) | throwError "Прежняя сторона"
    unless earlyRoles == before.roles do throwError "Изменён ранний срез"
    for i in [0,1,2,3] do
      let .ok (some holder) := readAt (Cross.point q i) | throwError "Нет данных по единице"
      unless holder == q.roles do throwError "Расхождение на общей части"
    let .ok none := readAt (Cross.point q 4) | throwError "Лишняя единица"
    let .ok none := readAt (Cross.point (claimAt (t 14) 0 2 "банк") 1)
      | throwError "Додумано незаявленное требование"
    let .error (u,v) := Cross.query (versions bad) order (Cross.point q 1)
      | throwError "Пропущено расхождение должников"
    unless (u == q.roles && v == bad.roles) || (v == q.roles && u == bad.roles) do
      throwError "Указаны неверные стороны"
  Lean.logInfo "Три версии, общая часть, разные срезы, повторы, пустой ответ и две конфликтующие записи"
set_option maxHeartbeats 32000000 in
run_cmd do
  let before := claimAt (t 11) 0 2 price.creditor
  let bundle := fun creditor day =>
    Cross.Packet.mk (revisedBook 4 18) (revisedBook 6 20) (fun _ => .ordinary)
      [saleOf price.debtor price.creditor creditor (t day) 0 2] [before] [claimAt (t 15) 0 2 creditor]
  let first := bundle "банк" 12
  let alternative := bundle "банк" 13
  let diverging := bundle fund 12
  let otherSource := Cross.Packet.mk (dataAt [account "B"] 18) (dataAt [account "B"] 20)
    (fun _ => .ordinary) [] [] []
  let localSolutions := Cross.Packet.bindings files watch0 eqs0 [()] [] []
  for c in [first,alternative,diverging,otherSource] do
    unless !(localSolutions c).isEmpty do throwError "Отдельный архив отвергнут"
  let group := fun other (b : Bool) => if b then other else first
  let solve := fun other => Cross.Family.search files watch0 eqs0 [()] [] [] (group other)
  for start in [false,true] do
    let f :: _ := solve alternative [false,true] start | throwError "Нет единой расшифровки"
    unless f src == "A" do throwError "Неверная общая привязка"
    unless (solve diverging [true,false] start).isEmpty do throwError "Разные кредиторы"
    unless (solve otherSource [false,true] start).isEmpty do throwError "Разные долги для одного источника"
  Lean.logInfo "Общие стороны и привязка источника для четырёх книг, две причины отказа"

set_option maxHeartbeats 48000000 in
run_cmd do
  let build := fun (names : List String) =>
    Cross.Packet.mk (dataAt (names.map account) 18) (dataAt (names.map account) 20)
        (fun _ => .ordinary) [] [] []
  let triangle := fun (i : Fin 3) =>
    if i == 0 then build ["A","B"] else if i == 1 then build ["B","C"] else build ["A","C"]
  let test := Cross.Family.passesSlice files watch0 eqs0 [()] [] [] triangle
  for pair in [[0,1],[1,2],[2,0]] do
    unless test pair do throwError "Попарная проверка не нашла общий долг"
  unless !test [0,1,2] do throwError "У трёх пар нет общей привязки"
  let bound := Cross.Family.limit files watch0 eqs0 [()] [] [] triangle 0
  unless bound >= 3 do throwError "Слишком малая граница несовместимости"
  Lean.logInfo m!"Три совместимые пары, несовместимая тройка, граница {bound}"
set_option maxHeartbeats 48000000 in
run_cmd do
  let k := Sales.Timed.OrderAudit.raw.debt
  let watch := fun (_ : Unit) => FiniteConsistency.Entry.mk () k (t 5 3) ⟨200,201⟩
  let snap := fun (paid : Bool) day =>
    let debt : Security.Installments String String :=
      ⟨k.2,"Д","К",1,2100,[⟨3,2100⟩],by decide,[⟨4,if paid then 201 else 200⟩]⟩
    let target := (Setoff.Claim.ofInstallments k.1 "рубль" debt).target
    let base := dataAt [account "A"] day
    {base with input := {base.input with book := {base.input.book with duties := duty k.1 debt 4 :: base.input.book.duties}},spans := [⟨target,t 5 3,200,1⟩]}
  let packetsByPayment := fun paid => Cross.Packet.mk (snap paid 18) (snap paid 20) (fun _ => .ordinary) [] [] []
  for paid in [true,false] do
    let f :: _ := Cross.Packet.bindings files watch eqs0 [()] [()] [] (packetsByPayment paid)
      | throwError "Квитанции отдельного архива {paid}"
    unless f src == "A" do throwError "Привязка платежа"
  let _ :: _ := Cross.Family.search files watch0 eqs0 [()] [] [] packetsByPayment [false,true] false
    | throwError "Без привязки платежа оставлен искусственный конфликт"
  unless (Cross.Family.search files watch eqs0 [()] [()] [] packetsByPayment [false,true] false).isEmpty do
    throwError "Одна квитанция погасила разные части"
  Lean.logInfo "Одинаковая привязка долга, несовместимые расшифровки одной квитанции"
set_option maxHeartbeats 26000000 in
run_cmd do
  let a := saleOf price.debtor price.creditor fund (t 12) 0 7
  let b := replaceBy fund (t 13) 3 7
  let packet := Cross.Packet.mk (fullBook 18) (twoChanges 16 11) (fun _ => .ordinary) [b,a] [] []
  let _ :: _ := Cross.Packet.bindings files watch0 eqs0 [()] [] [] packet
    | throwError "Книги без заявлений"
  let coord := fun day i => Cross.Coordinate.mk key0 (t day) i
  let .ok none := Cross.query packet.edition [false,true] (coord 13 3)
    | throwError "Присвоена незаявленная позиция"
  for order in [[true,false],[false,true]] do
    let readAt := fun day i => Cross.RecordBook.lookupAt packet.edition order (coord day i)
    for (day,i,debtor,owner,last) in [(11,3,price.debtor,price.creditor,none),
        (12,3,price.debtor,fund,some (t 12)),(13,3,incoming,fund,some (t 13)),
        (13,2,price.debtor,fund,some (t 12)),(19,12,price.debtor,price.creditor,none)] do
      let some v := readAt day i | throwError "Пропуск события {day} {i}"
      unless v.current.debtors == .sole debtor && v.current.creditor == owner && v.last == last do
        throwError "Неверная запись {day} {i}"
    unless (readAt 21 3).isNone && (readAt 18 16).isNone do throwError "Выход за границы"
  Lean.logInfo "Книги без заявлений, смена обеих сторон, дата последнего перехода и границы"

set_option maxHeartbeats 26000000 in
run_cmd do
  let build := fun day lo =>
    let deed := saleOf price.debtor price.creditor "банк" (t day) lo 2
    Cross.Packet.mk (revisedBook 4 18) (revisedBook 6 20) (fun _ => .ordinary)
      [deed] [] [claimAt (t 15) 1 1 "банк"]
  let first := build 12 0
  let archives := fun other (flag : Bool) => if flag then other else first
  let strictShared := fun other => Cross.Family.sharedArchive files watch0 eqs0 [()] [] []
    (archives other) [false,true] false
  let _ :: _ := strictShared first | throwError "Одинаковые архивы отвергнуты"
  for c in [build 13 0,build 12 1] do
    let books := Cross.Family.books (archives c)
    let sides := Cross.Family.sides [false,true]
    unless Cross.compatible books sides do throwError "Ложное расхождение заявлений"
    unless !(Cross.RecordBook.uniform books sides) && (strictShared c).isEmpty do
      throwError "Пропущено расхождение за пределами заявлений"
  Lean.logInfo "Совпадение заявлений при расхождении дат или частей в истории переходов"
end Hypotheses

set_option maxHeartbeats 10000000 in
run_cmd do
  let a := saleOf price.debtor price.creditor fund (t 12) 100 200
  let row : BundleRow := .scattered a {quantity := some 2}
  let l := claimAt (t 14) 0 1 fund
  let r := claimAt (t 14) 2 1 fund
  let gap := claimAt (t 14) 1 1 price.creditor
  let .unique [[x,y]] := scattered [row] [l,gap] [r]
    | throwError "Не найдены несмежные части"
  unless decide (Succession.Path.scope x = ⟨2,3⟩ ∧ Succession.Path.scope y = ⟨0,1⟩) do
    throwError "Неверная разметка"
  let .none := scattered [.single (.partialScope a (some 2) none)] [l,gap] [r]
    | throwError "Интервал пересёк оставшуюся часть"
  let .ambiguous _ _ := scattered [row] [l] []
    | throwError "Утрата альтернативных частей"
  let .none := scattered [.scattered a {quantity := some 2,required := [0,2],excluded := [2]}] [] []
    | throwError "Противоречие данных"
  let .unique [[_,_]] := scattered [.scattered a {required := [0,0,2],excluded := [1,3]}] [] []
    | throwError "Повтор подтверждения удвоил сумму"
  let late := saleOf price.debtor price.creditor fund (t 17) 0 1
  let .none := scattered [.scattered late {quantity := some 2,required := [0,3]}] [] []
    | throwError "Сохранён частичный переход при погашении"
  let partialDebt := replaceBy fund (t 13) 20 21
  let change : BundleRow := .scattered partialDebt {quantity := some 2,required := [0,2]}
  let .unique [[_,_],[_,_]] := scattered [change,.scattered a {quantity := some 2,required := [0,2]}]
      [ask (t 14) 0 1 (.sole incoming) fund,gap] [ask (t 14) 2 1 (.sole incoming) fund]
    | throwError "Смена двух сторон на несмежных частях"
  let must := Succession.Path.Revision.Archive.Gap.Bundle.forced files watch0 eqs0 [()] [] []
    (revisedBook 4 18) (revisedBook 4 20) (fun _ => .ordinary) [row] [l,gap] [] 0
  unless must 0 true && must 1 false do throwError "Общие выводы по неоднозначным разметкам"
  Lean.logInfo "Несмежные части, смена обеих сторон, противоречие, погашение и неоднозначность"

set_option maxHeartbeats 10000000 in
run_cmd do
  let a := saleOf price.debtor price.creditor fund (t 12) 100 200
  let q := claimAt (t 14) 3 7 fund
  let w := fullBook 20
  let .unique [d] := scopes w [.partialScope a (some 7) none] [q] []
    | throwError "Сумма и состав сторон не определили границы"
  unless decide (Succession.Path.scope d = ⟨3,10⟩) do throwError "Ошибочно восстановлен интервал"
  let .ambiguous [x] [y] := scopes w [.partialScope a (some 11) none] [] []
    | throwError "Скрыта неоднозначность"
  unless decide (Succession.Path.scope x ≠ Succession.Path.scope y) do throwError "Повтор одного варианта"
  let known := fun amount unit b => Succession.Path.Revision.Archive.Gap.forced
    files watch0 eqs0 [()] [] [] (fullBook 18) w (fun _ => .ordinary)
    [.partialScope a (some amount) none] [] [] 0 unit b
  unless known 11 5 true do throwError "Потеря общей единицы при неоднозначности"
  if known 11 0 true || known 11 0 false then throwError "Ложная определённость на границе"
  if known 13 0 false || known 13 0 true then throwError "Вывод из отсутствия решений"
  let .none := scopes w [.partialScope a (some 6) none] [q] []
    | throwError "Передано меньше, чем запрошено"
  let .none := scopes (revisedBook 6) [.partialScope a (some 7) none] [] []
    | throwError "Обрезание при пересмотре"
  let late := saleOf price.debtor price.creditor fund (t 17) 100 200
  let .unique [u] := scopes w [.partialScope late (some 9) none] [] []
    | throwError "Пропущено погашение трёх единиц"
  unless decide (Succession.Path.scope u = ⟨3,12⟩) do throwError "Передача после платежа"
  let .unique [v,_] := scopes w [.partialScope a (some 7) none,.fixed (replaceBy fund (t 13) 5 12)] [] []
    | throwError "Не учтено согласие при переводе"
  unless decide (Succession.Path.scope v = ⟨5,12⟩) do throwError "Границы после перевода"
  let .unique [z] := scopes w [.partialScope a none none]
      [q,claimAt (t 14) 0 3 price.creditor] [claimAt (t 14) 10 2 price.creditor]
    | throwError "Восстановление неизвестной суммы по двум книгам"
  unless decide (Succession.Path.scope z = ⟨3,10⟩) do throwError "Ошибка суммы"
  let later := saleOf price.debtor price.creditor fund (t 21) 0 1
  let .needsLimit := scopes w [.partialScope later (some 12) none] [] []
    | throwError "Молчаливое ограничение будущего номинала"
  let .ambiguous _ _ := scopes w [.partialScope later (some 12) (some 13)] [] []
    | throwError "Ограничение будущей суммы"
  Lean.logInfo "Восстановление границ по обеим книгам, платежу и переводу, проверена неоднозначность"

run_cmd do
  let old := fullBook 18
  let new := twoChanges 16 11
  let a := saleOf price.debtor price.creditor fund (t 12) 0 7
  let b := replaceBy fund (t 13) 3 7
  let .assign _k proposalX termsX partX := a | throwError "Документ уступки"
  let other : Doc := .assign counter
    {proposalX with move := ⟨advance.id,advance.debtor,advance.creditor,"банк",t 12⟩} termsX ⟨0,4⟩
  let q := ask (t 17) 3 4 (.sole incoming) fund
  let r : Demand String := ⟨⟨n.active.target,t 17,0,4⟩,⟨.sole advance.debtor,"банк"⟩⟩
  for docs in [[a,b,other],[other,b,a],[b,other,a]] do
    let .ok (some (_, f :: _)) := archive old new docs [q,r] [r,q,claimAt (t 17) 12 4 price.creditor]
      | throwError "Реестр по двум обязательствам"
    unless f src == "A" do throwError "Потеря привязки"
  let .ok (some (_, _ :: _)) := archive old new [] [] []
    | throwError "Книги без переходов"
  let .ok none := archive old new [a,b,.assign "нет договора" proposalX termsX partX] [q] [q]
    | throwError "Документ без карточки"
  let .error (.path .wrongPosition) := archive old new [a,b,other,other] [q] [q]
    | throwError "Повтор неистребованной уступки"
  let .ok none := archive old new [a,b] [] [ask (t 11) 0 1 (.sole price.debtor) fund]
    | throwError "Время уступки"
  let .ok none := archive old new [saleOf price.debtor price.creditor fund (t 17) 0 3] [] []
    | throwError "Незаявленная передача уже погашенной части"
  let .error (.path (.noTitle .personal)) := Succession.Path.Revision.Archive.evaluate
      files watch0 eqs0 [()] [] [] old new (fun k => if k = key1 then .maintenance else .ordinary)
      [a,b,other] [q] [q] | throwError "Перенос личного требования"
  let .ok (some (_, _ :: _)) := archive old new [a,b,saleOf incoming fund "банк" (t 21) 3 7] [q] [q]
    | throwError "Будущая уступка затронула прошлое"
  let .ok none := archive old (dataAt [account "A"] 20)
      [saleOf price.debtor price.creditor fund (t 19) 3 7] [] []
    | throwError "Нет книги, в которой переход уже действует"
  Lean.logInfo "Реестр из двух книг и общей пачки документов, проверены также незаявленные переходы"

run_cmd do
  let ds := [replaceBy fund (t 13) 3 7,saleOf price.debtor price.creditor fund (t 12) 0 7]
  let q := ask (t 17) 3 4 (.sole incoming) fund
  let old := fullBook 18
  let review := fun w => Succession.Path.Revision.verdict files watch0 eqs0 [()] [] []
    old w (doubleReg ds) [q] [q]
  for amount in [7,12,16] do
    for refund in [4,7,11] do
      let w := twoChanges amount refund
      let plan := Succession.Path.Revision.detect old w
      unless plan.contains (key0,amount) == (amount != 12) &&
          plan.contains (key1,refund) == (refund != 7) &&
          plan.length == (if amount == 12 then 0 else 1) + (if refund == 7 then 0 else 1) do
        throwError "Неверно восстановлены суммы {amount} и {refund}"
      let .ok (.unique f) := review w | throwError "Нет единственной привязки {amount} и {refund}"
      unless f src == "A" do throwError "Потеря привязки"
  let .ok (.ambiguous f g) := review (twoChanges 16 11 true)
    | throwError "Пропущена альтернативная привязка"
  unless f src != g src do throwError "Повтор не является альтернативой"
  let .ok .none := review (twoChanges 16 11 false true) | throwError "Подмена стороны"
  let .ok .none := Succession.Path.Revision.verdict files watch0 eqs0 [()] [] []
      old (twoChanges 16 11) (register (evidence ds)) [q] [q]
    | throwError "Нет основания для второго пересмотра"
  let .error (.path .wrongPosition) := review (twoChanges 6 11)
    | throwError "Пересмотр обрезал уступку"
  Lean.logInfo "Восстановление двух номиналов, девять пар сумм, неоднозначность и отказы"

run_cmd do
  let ds := [replaceBy fund (t 13) 3 7,saleOf price.debtor price.creditor fund (t 12) 0 7]
  let q := ask (t 17) 3 4 (.sole incoming) fund
  let paid := claimAt (t 17) 0 3 fund
  let old := fullBook 18
  let new := revisedBook 16
  let .ok (some (_, f :: _)) := revise old new ds [(key0,16)] [q] [q,claimAt (t 17) 12 4 price.creditor]
    | throwError "Увеличение и один общий комплект квитанций"
  unless f src == "A" do throwError "Иная привязка сделки"
  let .ok (some (_, _ :: _)) := revise old (revisedBook 7) ds [(key0,7)] [q] [q]
    | throwError "Допустимое уменьшение"
  let .ok (some (_, _ :: _)) := revise old (fullBook 20) ds [] [q] [q]
    | throwError "Стабильный номинал"
  for plan in [[],[(key0,17)],[(key0,16),(key0,15)],[(key0,15),(key0,16)],[(key0,16),((contract,"нет"),4)]] do
    let .ok (some (_, [])) := revise old new ds plan [] []
      | throwError "Изменение не подтверждено обеими книгами"
  let .ok none := revise old new ds [(key0,16)] [q] [paid]
    | throwError "Погашенная часть вновь доступна"
  let .error (.path .wrongPosition) := revise old (revisedBook 6) ds [(key0,6)] [q] [q]
    | throwError "Обрезан ранее переданный участок"
  let .ok none := revise old new ds [(key0,16)] [q] [claimAt (t 17) 12 4 fund]
    | throwError "Уступка за прежними границами"
  Lean.logInfo "Проверена единая история двух номиналов с платежом и переводом долга"

run_cmd do
  let f : Succession.Path.File String := ⟨⟨target0,12⟩,.ordinary,
    [saleOf price.debtor price.creditor fund (t 12) 0 7,replaceBy fund (t 13) 3 7]⟩
  let mut count := 0
  for n in [3:21] do
    let reg := register (.sequence (Succession.Path.resize f n))
    let check := examineBook reg (resizedBook n)
    let cut := t 14
    let fits := decide (7 ≤ n)
    unless Succession.Path.acceptsFace cut f n == fits do throwError "Граница переходов {n}"
    let .ok true := check [claimAt (t 11) 0 n price.creditor]
      | throwError "Будущий переход изменил предыдущую дату {n}"
    if fits then
      let .ok true := check [ask cut 3 4 (.sole incoming) fund,claimAt cut 0 3 fund]
        | throwError "Изменились старые переходы {n}"
      if 12 < n then
        let .ok true := check [claimAt cut 12 (n-12) price.creditor]
          | throwError "Потеряны новые единицы {n}"
        let .ok false := check [claimAt cut 12 (n-12) fund]
          | throwError "Уступка распространилась на прибавку {n}"
      let .ok false := check [claimAt (t 17) 0 3 fund]
        | throwError "Пересмотр восстановил оплаченный участок {n}"
    else
      let .error (.path .wrongPosition) := check [claimAt cut 0 3 fund]
        | throwError "Допущено обрезание уступки {n}"
    count := count + 1
  Lean.logInfo m!"Проверено вариантов номинала {count}"

run_cmd do
  let mut count := 0
  for mode in [Succession.Path.Liability.solidary,.subsidiary] do
    let solid := mode == .solidary
    let pair : String → String → Debtors String := if solid then Debtors.solidary else Debtors.subsidiary
    let first := retain (if solid then .solidary else .subsidiary)
    let other : Succession.Path.Liability := if solid then .subsidiary else .solidary
    for seat in [Succession.Path.Seat.first,.second] do
      let left := seat == .first
      let opposite : Succession.Path.Seat := if left then .second else .first
      let old := if left then price.debtor else incoming
      let keep := if left then incoming else price.debtor
      let put := fun (x y : String) => if left then pair x y else pair y x
      let next := "замена"
      let second := sub mode seat old next keep price.creditor 12 3 7
      let third := sub mode opposite keep "четвёртый" next price.creditor 13 3 7
      let fourth := if left then resell mode next "четвёртый" else resell mode "четвёртый" next
      let start := ask (t 11) 0 12 (put old keep) price.creditor
      let middle := ask (t 12) 3 4 (put next keep) price.creditor
      let finish := ask (t 14) 3 4 (put next "четвёртый") fund
      let .ok (some (_, _ :: _)) := strict [fourth,second,first,third] [start,middle] [finish]
        | throwError "Две замены и уступка"
      let .ok false := trial (evidence [first,second,third,fourth]) [ask (t 14) 3 4 (put next keep) fund]
        | throwError "Выбывший должник"
      for bad in [sub other seat old next keep price.creditor 12 3 7,
          sub mode opposite old next keep price.creditor 12 3 7,
          sub mode seat old next "чужой" price.creditor 12 3 7,
          sub mode seat old next keep fund 12 3 7] do
        let .error (.path .wrongPosition) := trial (evidence [first,bad]) [middle]
          | throwError "Подмена стороны или режима"
      for bad in [old,next,price.creditor] do
        let .error (.path .conflictingParty) := trial
            (evidence [first,sub mode seat old next bad price.creditor 12 3 7]) [middle]
          | throwError "Совпадение оставшегося участника"
      let .error (.path .notReplacement) := trial
          (evidence [first,sub mode seat old next keep price.creditor 12 3 7 .solidary]) [middle]
        | throwError "Присоединение вместо выбытия"
      let .error (.path (.noTransfer .noConsent)) := trial
          (evidence [first,sub mode seat old next keep price.creditor 12 3 7 .ordinary .debtors]) [middle]
        | throwError "Замена без согласия"
      for lo in [0:12] do
        for hi in [lo+1:13] do
          for who in [old,next] do
            let expected := if who == old then decide (hi ≤ 3 ∨ 7 ≤ lo) else decide (3 ≤ lo ∧ hi ≤ 7)
            let .ok ok := trial (evidence [first,second]) [ask (t 12) lo (hi-lo) (put who keep) price.creditor]
              | throwError "Ошибка замены"
            unless ok == expected do throwError "Ошибка границ {lo}–{hi}"
            count := count + 1
  Lean.logInfo m!"Замена одного из двух должников, число сочетаний {count}"

run_cmd do
  let mut checked := 0
  for mode in [Succession.Path.Liability.solidary,.subsidiary] do
    let solid := mode == .solidary
    let who : Debtors String := if solid then .solidary price.debtor incoming else .subsidiary price.debtor incoming
    let other : Succession.Path.Liability := if solid then .subsidiary else .solidary
    let first := retain (if solid then .solidary else .subsidiary)
    let j := pairSale mode price.creditor fund 12 0 7
    let second : Doc := .jointSale j
    let third : Doc := .jointSale (pairSale mode fund "банк" 13 3 7)
    let q := ask (t 14) 3 4 who "банк"
    let .ok (some (_, _ :: _)) := strict [third,first,second] [ask (t 11) 0 12 who price.creditor]
        [q,ask (t 14) 0 3 who fund,ask (t 14) 7 5 who price.creditor]
      | throwError "Уступка с двумя должниками"
    let .ok false := trial (evidence [first,second,third]) [claimAt (t 14) 3 4 "банк"]
      | throwError "Потерян должник"
    for bad in [saleOf price.debtor price.creditor fund (t 12) 0 7,
        .jointSale {j with mode := other},.jointSale {j with original := j.incoming,incoming := j.original}] do
      let .error (.path .wrongPosition) := trial (evidence [first,bad]) [q]
        | throwError "Изменение состава должников"
    for bad in [{j with original := {j.original with consent := none}},
        {j with incoming := {j.incoming with consent := j.original.consent}}] do
      let .error (.path (.noTitle .lawProhibits)) := trial (evidence [first,.jointSale bad]) [q]
        | throwError "Пропущено обязательное по условиям согласие"
    for bad in [j.original,{j.incoming with id := "другая сделка"},
        {j.incoming with move := {j.incoming.move with effective := t 13}},
        {j.incoming with move := {j.incoming.move with toParty := "банк"}}] do
      let .error (.path .inconsistentSale) := trial (evidence [first,.jointSale {j with incoming := bad}]) [q]
        | throwError "Несовместимые данные одной сделки"
    for buyer in [price.debtor,incoming] do
      let .error (.path .merger) := trial (evidence [first,.jointSale (pairSale mode price.creditor buyer 12 0 7)]) [q]
        | throwError "Совпадение с одним из должников"
    for lo in [0:12] do
      for hi in [lo+1:13] do
        for owner in [price.creditor,fund,"банк"] do
          let expected := if owner == price.creditor then decide (7 ≤ lo)
            else if owner == fund then decide (hi ≤ 3) else decide (3 ≤ lo ∧ hi ≤ 7)
          let .ok ok := trial (evidence [first,second,third]) [ask (t 14) lo (hi-lo) who owner]
            | throwError "Ошибка сверки"
          unless ok == expected do throwError "Неверная доля {lo}–{hi} у {owner}"
          checked := checked + 1
  Lean.logInfo m!"Два должника, три кредитора, проверено {checked} сочетаний"

run_cmd do
  let a := saleOf price.debtor price.creditor fund (t 12 1) 0 7
  let b := replaceBy fund (t 13) 0 7
  let c := saleOf incoming fund "банк" (t 14) 3 7
  let initialClaim := claimAt (t 12) 0 12 price.creditor
  let middle := claimAt (t 12 1) 0 7 fund
  let finalClaim := ask (t 14) 3 4 (.sole incoming) "банк"
  let kept := claimAt (t 14) 7 5 price.creditor
  let left := ask (t 14) 0 3 (.sole incoming) fund
  let ds := [a,b,c]
  let .ok true := trial (evidence ds) [initialClaim,middle,left,finalClaim,kept]
    | throwError "Цепочка переходов"
  let .ok false := trial (evidence ds) [claimAt (t 14) 3 4 "банк"]
    | throwError "Прежний должник"
  let .ok false := trial (evidence ds) [ask (t 14) 0 7 (.sole incoming) fund]
    | throwError "Захват перепроданной части"
  let .error (.path .wrongPosition) := trial (evidence [a,replaceBy price.creditor (t 13) 0 7]) [kept]
    | throwError "Согласие бывшего кредитора"
  let .error (.path .wrongPosition) := trial (evidence [a,replaceBy fund (t 13) 0 8]) [kept]
    | throwError "Захват соседней единицы"
  let .error (.path .wrongPosition) := trial (evidence [a,replaceBy fund (t 12) 0 7 .three (some (t 13))]) [kept]
    | throwError "Подпись до приобретения права"
  let .error (.path .wrongPosition) := trial (evidence [a,replaceBy fund (t 12 1) 0 7]) [kept]
    | throwError "Одновременные переходы на одной части"
  let .error (.path (.noTransfer .noConsent)) := trial (evidence [a,replaceBy fund (t 13) 0 7 .debtors]) [kept]
    | throwError "Нет согласия"
  let firstDebt := replaceBy price.creditor (t 11) 0 12
  let secondSale := saleOf incoming price.creditor fund (t 12 1) 0 7
  let .ok true := trial (evidence [firstDebt,secondSale]) [ask (t 13) 0 7 (.sole incoming) fund]
    | throwError "Уступка после перевода"
  let .error (.path .wrongPosition) := trial (evidence [firstDebt,a]) [kept]
    | throwError "Уступка с прежним должником"
  let other := replaceBy price.creditor (t 12 1) 7 12
  for order in [[a,other],[other,a]] do
    let .ok true := trial (evidence order) [middle,ask (t 14) 7 5 (.sole incoming) price.creditor]
      | throwError "Независимые переходы"
  let .ok false := trial (evidence [replaceBy price.creditor (t 17) 0 7])
      [ask (t 18) 3 4 (.sole incoming) price.creditor] | throwError "Перевод погашенной части"
  let .ok (some (_, f :: _)) := strict [c,b,a] [initialClaim] [left,finalClaim,kept]
    | throwError "Общая история двух версий"
  unless f src == "A" do throwError "Потеря идентификатора"
  let early := replaceBy price.creditor (t 11) 0 7
  let .assume aTmp dataTmp _ portionTmp := early | throwError "Документ"
  let mistaken : Doc := .assume aTmp dataTmp (t 15) portionTmp
  let .error (.path .dateMismatch) := trial (evidence [mistaken]) [kept]
    | throwError "Поздняя дата скрыла вступивший в силу перевод"
  let .assign keyTmp dealTmp rulesTmp areaTmp := a | throwError "Уступка"
  let prohibited : Doc := .assign keyTmp dealTmp {rulesTmp with assignmentForbidden := true} areaTmp
  let .error (.path (.noTitle .lawProhibits)) := trial (evidence [prohibited]) [middle]
    | throwError "Запрет уступки"
  let .error (.path .merger) := trial
      (evidence [saleOf price.debtor price.creditor price.debtor (t 12) 0 7]) [kept]
    | throwError "Совпадение сторон"
  let .error (.path .wrongPosition) := trial (evidence [a,a]) [middle]
    | throwError "Повтор уступки"
  let .ok true := trial (evidence [a,other,c]) [initialClaim]
    | throwError "Будущие переходы затронули прошлое"
  let .ok true := trial (evidence [a,b]) [ask (t 17) 3 4 (.sole incoming) fund]
    | throwError "Платёж после перевода"
  let .ok false := trial (evidence [a,b]) [ask (t 17) 0 7 (.sole incoming) fund]
    | throwError "Потерян платёж после перевода"
  for order in [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]] do
    let sorted := Succession.Path.normalize (register (evidence order))
    let .ok true := examineBook sorted (fullBook 20) [initialClaim,middle,finalClaim,kept,left]
      | throwError "Результат зависит от порядка документов"
  for order in [[a,b,a],[a,a,b],[b,a,a]] do
    let sorted := Succession.Path.normalize (register (evidence order))
    let .error (.path .wrongPosition) := examineBook sorted (fullBook 20) [kept]
      | throwError "Повтор перехода потерян при сортировке"
  let mut count := 0
  for lo in [0:12] do
    for hi in [lo+1:13] do
      for owner in [price.creditor,fund] do
        let changed := replaceBy owner (t 13) lo hi
        let ok := if owner == fund then decide (hi ≤ 7) else decide (lo ≥ 7)
        match trial (evidence [a,changed]) [ask (t 14) lo (hi-lo) (.sole incoming) owner] with
        | .ok true => unless ok do throwError "Принята неверная часть {lo}–{hi}"
        | .error (.path .wrongPosition) => if ok then throwError "Потеряна часть {lo}–{hi}"
        | _ => throwError "Неожиданный итог для {lo}–{hi}"
        count := count + 1
  Lean.logInfo m!"После уступки проверено {count} сочетаний кредитора и части перевода"
  Lean.logInfo "Проверены обе очередности смены сторон, перепродажа, согласие, границы и остаток"
end ChangeTests
LEAN
