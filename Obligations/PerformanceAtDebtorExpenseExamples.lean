import Obligations.PerformanceAtDebtorExpense
import Obligations.CoverDamageExamples

namespace Obligations.PerformanceAtDebtorExpenseExamples
open Damages Damages.AtDebtorExpense
open Surety (Moment)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (t day)
private def no (day : Nat) := ClaimTransfer.Statutory.Evidence.decided false (t day)
private def construction := ContractTransferExamples.construction
private def r := CoverDamageExamples.endWork.ref
-- Это вариант того же подряда с продолжающим действовать договором.
private def f : File String String :=
  {ref := r,market := {place := "Тула",currency := "рубль"},completeThrough := t 30,
   heads := [⟨"штраф покупателю",t 22,yes 22,.actual (.established 900 (t 22))⟩]}
private def price : Cover.WorkPrice String := ⟨r.contract,r.duty,"цена",10,1000,0⟩
private def hired : Job String String :=
  {ref := r,id := "бригада",orderedBy := r.creditor,route := .thirdParty "другая бригада" (.admitted 2600 (t 24)),
   item := "секция",units := 2,ordered := t 22,known := t 22,timely := yes 22,
   ended := some (.obtained,t 25,t 25),savedPrice := some ⟨"уменьшение А",t 25,t 25,2000⟩}
private def own : Job String String :=
  {ref := r,id := "своими силами",orderedBy := r.creditor,route := .own,item := "секция",
   units := 2,ordered := t 24,known := t 24,timely := yes 24,ended := some (.obtained,t 27,t 27),
   savedPrice := some ⟨"уменьшение Б",t 27,t 27,2000⟩}
private def cost (j : Job String String) (id : String) (k : CostKind) (n day : Nat) : Cost String String :=
  ⟨r,id,j.id,r.creditor,f.market.currency,k,n,t day,t day,true,yes day⟩
private def quote := {cost hired "смета" .providerFee 2800 22 with incurred := false}
private def fee := cost hired "счёт бригады" .providerFee 2800 25
private def materials := cost own "материалы" .ownResources 1400 26
private def labor := cost own "труд" .ownResources 800 27
private def improvement := {cost own "улучшение" .incidental 300 27 with necessary := no 27}
private def book : Book String String :=
  {rules := ⟨.work,none,none⟩,completeThrough := t 30,jobs := [hired,own],costs := [quote,fee,materials,labor,improvement]}
private def positionOn (day : Nat) (bk := book) (file := f) (c := construction) :=
  (workClaim c file price "замена" id bk (t day) (t 30) (fun _ => .liable) Prod.mk).map
    (fun (p,a) => (p.originalRemaining,p.replacement.obtained,p.available,p.necessaryCosts,p.saved,a.damages))

example :
    positionOn 20 = .ok (4,0,4,0,0,0) ∧
    positionOn 22 = .ok (4,0,2,0,0,900) ∧
    positionOn 24 = .ok (4,0,0,0,0,900) ∧
    positionOn 25 = .ok (4,2,0,2600,2000,1500) ∧
    positionOn 27 = .ok (4,4,0,4800,4000,1700) ∧
    positionOn 27 {book with jobs := [own,hired,own],costs := book.costs.reverse ++ [fee]} =
      .ok (4,4,0,4800,4000,1700) ∧
    positionOn 27 {book with jobs := [{hired with savedPrice := none},{own with savedPrice := none}]} =
      .ok (4,4,0,4800,0,5700) := by
  repeat' first | apply And.intro | rfl

private def paid (credit : Credit String) (id : String) (n : Nat) : Receipt String String :=
  ⟨r,id,f.market.currency,t 28,t 28,credit,n⟩
private def reconciled := {f with receipts :=
  [paid (.restored "замена") "возмещена часть расходов" 200,paid .paidDamages "платёж по убыткам" 500]}
private def jobOnly := {book with jobs := [hired],costs := [quote,fee]}
private def plan (qty : Nat) : Proposal String String :=
  ⟨r,r.creditor,"секция",qty,.thirdParty "другая бригада" (.admitted 2600 (t 21)),2600,yes 21⟩
private def may (day : Nat) (q : Proposal String String) (bk := book) :=
  workMayArrange construction price "Тула" id bk q (t day) (t 30)

example :
    positionOn 28 book reconciled = .ok (4,4,0,4800,4000,1000) ∧
    positionOn 27 {book with costs := fee :: {fee with amount := 3000} :: book.costs} =
      .error (.damages (.conflictingEntry "счёт бригады")) ∧
    positionOn 27 {book with costs := [{materials with necessary := .pending}]} = .error (.damages (.factNeeded "материалы")) ∧
    positionOn 27 {book with jobs := [{hired with units := 3},own]} = .error .history ∧
    positionOn 27 {jobOnly with jobs := [{hired with route := .thirdParty r.debtor (.reasonable (yes 22))}]} = .error (.damages .scope) ∧
    positionOn 27 {jobOnly with jobs := [{hired with route := .thirdParty "бригада" (.reasonable (no 24))}]} =
      .error (.damages (.marketEvidence "бригада")) ∧
    positionOn 27 {jobOnly with rules := ⟨.work,some (.contract,yes 20),none⟩} = .ok (4,2,2,0,2000,900) ∧
    may 20 (plan 1) = .ok false ∧ may 21 (plan 4) = .ok true ∧ may 22 (plan 3) = .ok false ∧
    may 22 (plan 2) = .ok true ∧ may 24 (plan 1) = .ok false ∧
    may 21 {plan 1 with fee := 2601} = .ok false ∧
    may 21 {plan 1 with timely := .pending} = .error (.damages (.factNeeded r.episode)) ∧
    may 21 (plan 1) {book with rules := ⟨.other,none,none⟩} = .ok false ∧
    may 21 (plan 1) {book with rules := ⟨.service,some (.natureOfDuty,yes 20),none⟩} = .ok false ∧
    may 21 {plan 1 with route := .own} {book with rules := ⟨.service,some (.contract,yes 20),none⟩} = .ok true := by
  repeat' first | apply And.intro | rfl

private def originalAct (day n : Nat) :=
  let entry := ClaimTransfer.Entry.mk r.duty "акт подрядчика" (t day)
    (DebtAssumption.Posting.external (Key := String) ⟨r.debtor,r.creditor,"секция",n,.principal⟩)
  {construction with performance := construction.performance ++ [entry]}
example :
    positionOn 23 jobOnly f (originalAct 23 1) = .ok (3,0,1,0,0,900) ∧
    positionOn 27 book f (originalAct 23 1) = .error .history ∧
    positionOn 27 book f (originalAct 22 1) = .error .history ∧
    may 23 (plan 3) {jobOnly with jobs := [{hired with ended := some (.abandoned,t 23,t 23)}]} = .ok true ∧
    (workClaim construction reconciled price "замена" id book (t 28) (t 30) (fun _ => .liable) Prod.mk).map
      (fun (_,a) => a.damagesDuty) = .ok (some ⟨r.debtor,r.creditor,.perform ("рубль",1000)⟩) := by
  repeat' first | apply And.intro | rfl

end Obligations.PerformanceAtDebtorExpenseExamples
