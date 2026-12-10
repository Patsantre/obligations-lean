import Obligations.TransferredRights
import Obligations.ClaimTransferExamples

namespace Obligations.ClaimScopeExamples
open ClaimTransfer
open Surety (Moment)
private abbrev Asset := SecurityPayment.Asset String
private abbrev F := File String String Asset
private abbrev P := Posting String String Asset
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def old := "арендодатель"
private def buyer := "фонд"
private def giver := "арендатор"
private def lease := ClaimTransferExamples.lease
def splitLease : File String String (SecurityPayment.Asset String) := {lease with scope := {principal := .amount 4000}}
private def receipt (recipient : String) (n : Nat) (asset := lease.claim.item) : Payment String Asset :=
  ⟨giver,recipient,asset,n,false⟩
private def row (id : String) (d h : Nat) (e : P) := Entry.mk lease.claim.id id (t d h) e
private def notice : Notice String String := {
  deal := lease.proposal.id,right := lease.claim.id,sender := old,addressedTo := giver,namedCreditor := buyer
  identifiesScope := true,form := .signedPaper,sent := t 6 12,delivery := .received (t 8 12)}
private def payments := [row "до уведомления" 7 9 (.payAllocated (receipt old 5000) 3000),
  row "фонду" 8 16 (.pay (receipt buyer 1000)),row "своя доля" 9 10 (.pay (receipt old 2000)),
  row "передача" 10 10 (.forward "до уведомления" ⟨old,buyer,lease.claim.item,2000,false⟩),
  row "ошибка" 11 9 (.payAllocated (receipt old 1000) 0),
  row "дошедшая часть" 12 9 (.forward "ошибка" ⟨old,buyer,lease.claim.item,500,false⟩)]
private def book := {splitLease with payments,notices := [notice]}
private def balances (f : F) (cut : Moment) := (f.atTime cut).map fun s =>
  (if s.finding.passes then (s.retained,s.holderBalance) else (s.remaining,0),
   s.discharged,s.toForward,s.misdirected,s.otherUnapplied)

example :
    balances book (t 5 18) = .ok ((10000,0),0,0,0,0) ∧
    balances book (t 6 9) = .ok ((6000,4000),0,0,0,0) ∧
    balances book (t 7 18) = .ok ((3000,2000),5000,2000,0,0) ∧
    balances book (t 8 18) = .ok ((3000,1000),6000,2000,0,0) ∧
    balances book (t 9 18) = .ok ((1000,1000),8000,2000,0,0) ∧
    balances book (t 10 18) = .ok ((1000,1000),8000,0,0,0) ∧
    balances book (t 11 18) = .ok ((1000,1000),8000,0,1000,0) ∧
    balances book (t 12 18) = .ok ((1000,500),8500,0,500,0) ∧
    (book.mainHistory (t 9 18)).map (fun h => h.moves.length) = .error .partialTitle := by
  repeat' first | apply And.intro | rfl

example :
    let early := row "до уступки" 5 8 (.pay (receipt old 7000))
    let whole := {splitLease with payments := [early]}
    let unclear := {splitLease with payments := [row "перевод" 7 8 (.pay (receipt old 5000))]}
    let allPaid := {splitLease with payments := [row "всё" 7 8 (.pay (receipt old 11000))]}
    let excess := {splitLease with payments := [row "только фонду" 7 8 (.pay (receipt buyer 8000))]}
    balances whole (t 6 9) = .ok ((0,3000),7000,0,0,0) ∧
    balances unclear (t 7 18) = .error .paymentAllocation ∧
    balances allPaid (t 7 18) = .ok ((0,0),10000,4000,0,1000) ∧
    balances excess (t 7 18) = .ok ((6000,0),4000,0,0,4000) ∧
    balances {splitLease with scope := {principal := .amount 4000,statute := .prohibits}} (t 6 9) =
      .ok ((10000,0),0,0,0,0) ∧
    (Portion.fraction 1 3).resolve 10000 = .error .fractionalUnit := by
  repeat' first | apply And.intro | rfl

private def grain := SecurityPayment.Asset.goods "пшеница третьего класса, кг"
private def supply (s : Scope) : F := {lease with claim := {lease.claim with item := grain,monetary := false,quantity := 100},scope := s}
private def pickup : Scope := {principal := .amount 40,divisible := some true,significantlyHarder := some false}
private def freight := {pickup with significantlyHarder := some true}
example :
    let delivery := supply {freight with burdenTitle := .passed}
    let accepted := {delivery with notices := [notice],payments := [row "партия" 9 9 (.pay (receipt old 100 grain))]}
    balances (supply pickup) (t 6 9) = .ok ((60,40),0,0,0,0) ∧
    balances (supply freight) (t 6 9) = .error .burdensomeTitle ∧
    balances accepted (t 9 9) = .ok ((0,0),100,40,0,0) ∧
    ({accepted with scope := freight} : F).principalTotals (t 9 9) = .ok (0,100) ∧
    balances (supply {pickup with divisible := none}) (t 6 9) = .error .divisibilityEvidence ∧
    balances (supply {pickup with divisible := some false}) (t 6 9) = .ok ((100,0),0,0,0,0) ∧
    balances (supply {pickup with nonmoneyAgreement := .prohibits}) (t 6 9) = .ok ((100,0),0,0,0,0) ∧
    balances (supply {freight with nonmoneyAgreement := .permits}) (t 6 9) = .ok ((60,40),0,0,0,0) := by
  repeat' first | apply And.intro | rfl

private def loan : Security.Installments String String :=
  ⟨"кредит","заёмщик","банк",0,10000,[⟨9,10000⟩],by decide,[]⟩
private def credit : F := {lease with
  claim := Claim.ofPosition (loan.position 4) lease.claim.item
  proposal := {lease.proposal with move := ⟨loan.id,loan.debtor,loan.creditor,buyer,t 6 9⟩}}
private def creditPart := {credit with scope := {principal := .amount 4000}}

private def component (kind : Component) (amount : Nat) : RelatedRight String String := {
  id := "начисление",principal := loan.id,principalDebtor := loan.debtor,creditor := loan.creditor,obligor := loan.debtor,
  valuedAt := lease.proposal.move.effective,kind,units := amount}
private def acc := component .loanInterest 50
example :
    credit.relatedShares acc = .ok ⟨0,50⟩ ∧ credit.relatedShares (component .penalty 300) = .ok ⟨0,300⟩ ∧
    credit.relatedShares (component .defaultInterest 120) = .ok ⟨0,120⟩ ∧
    creditPart.relatedShares acc = .error .attribution ∧
    creditPart.relatedShares {acc with attribution := .uniformRate} = .ok ⟨30,20⟩ ∧
    creditPart.relatedShares {acc with attribution := .established 40} = .ok ⟨10,40⟩ ∧
    credit.relatedShares {acc with agreement := .stays} = .ok ⟨50,0⟩ ∧
    credit.relatedShares {acc with agreement := .stays,statute := some (.specified (.amount 15))} = .ok ⟨35,15⟩ ∧
    credit.relatedShares {acc with principal := "пеня арендатора"} = .error .identity ∧
    credit.relatedShares {acc with valuedAt := t 7 12} = .error .valuationDate := by
  repeat' first | apply And.intro | rfl

private def calendar (_ : Nat) : InterestForUse.Day := ⟨.common,none,none,some 3650⟩
private def income (f : F) (right : FutureInterest) (endDay := 8) :=
  (f.interestAfter 6 endDay 18 right (.revised (some .agreement)) calendar).map fun (a,b) =>
    (a.quote .one .exact,b.quote .one .exact)
example :
    income splitLease .followsPrincipal = .ok (.ok 12,.ok 8) ∧
    income book .followsPrincipal = .ok (.ok 6,.ok 3) ∧ income book .reserved = .ok (.ok 9,.ok 0) ∧
    income book .allToAssignee = .ok (.ok 0,.ok 9) := by repeat' first | apply And.intro | rfl

private def surety : Surety.Terms String String := {
  id := "П",debtor := giver,creditor := old,surety := "поручитель",formation := .writtenAgreement
  scope := .specified lease.claim.id,effectiveFrom := 1,totalPaymentLimit := some 5000}
private def secured : Surety.Debt String String := {id := lease.claim.id,debtor := giver,creditor := old,overduePrincipal := 10000}
example :
    let cover := splitLease.principalCover (t 6 18) surety secured []
    let report := fun (s : SharedCover) => (s.callable .original,s.callable .assignee,s.available)
    cover.map report = .ok (5000,4000,5000) ∧
    cover.map (fun s => report (s.pay .assignee 3000)) = .ok (2000,1000,2000) ∧
    (lease.principalCover (t 6 18) surety secured []).map report = .ok (0,5000,5000) ∧
    (splitLease.principalCover (t 6 18) surety {secured with overduePrincipal := 2000} []).map report =
      .error .attribution ∧
    (splitLease.principalCover (t 6 18) surety {secured with overduePrincipal := 2000} [] (dueForAssignee := some 600)).map report =
      .ok (1400,600,2000) := by repeat' first | apply And.intro | rfl

private def recover : Surety.RecoveryFile String String := {
  terms := {surety with totalPaymentLimit := none}
  loan := ⟨lease.claim.id,giver,old,1,10000,[⟨5,10000⟩],by decide,[]⟩
  journal := [⟨lease.claim.id,8,.principal,4000,some surety.id⟩]}
example : sharesAfterSurety recover 7 = .ok ⟨10000,0⟩ ∧ sharesAfterSurety recover 8 = .ok ⟨6000,4000⟩ ∧
    sharesAfterSurety {recover with returnedToSurety := [⟨9,1000⟩]} 9 = .ok ⟨6000,3000⟩ := by
  exact ⟨rfl,rfl,rfl⟩

private def exercise : ExerciseTerms := {
  maturity := .fixed ⟨9,9,by decide⟩, condition := some (.occurrence ⟨some 10,none⟩)
  firstDayTimeBarred := some 12,pleadedOn := some 13}
private def court (f : F) (day : Nat) := f.enforceableClaims exercise (t day 18) (fun _ n => n)
example :
    court splitLease 8 = .ok (.notDue,none,none) ∧ court splitLease 9 = .ok (.notDue,none,none) ∧
    court splitLease 12 = .ok (.enforceable,some ⟨giver,old,.perform 6000⟩,some ⟨giver,buyer,.perform 4000⟩) ∧
    court splitLease 13 = .ok (.timeBarred,none,none) ∧
    balances splitLease (t 13 18) = .ok ((6000,4000),0,0,0,0) := by repeat' first | apply And.intro | rfl

private def alternative : ChoiceSettlement.AlternativeDuty String String := {
  debtor := giver,creditor := old,terms := {
    available := fun x => x = .perform "пшеница" ∨ x = .perform "рожь"
    multiple := ⟨.perform "пшеница",.perform "рожь",by decide,Or.inl rfl,Or.inr rfl⟩
    holder := .debtor}}
example :
    let f := supply {principal := .whole}
    let result := (f.alternativeAt f.claim.id alternative (t 7 18)).toOption.join
    result.map (fun d => (d.creditor,d.terms.holder)) = some (buyer,ChoiceOfPerformance.Holder.debtor) ∧
    ∀ d, result = some d → ChoiceOfPerformance.Fixes d.terms .awaitingChoice (.choiceBy .debtor) (.fixed (.perform "рожь")) := by
  constructor
  · rfl
  · intro d h
    change some {alternative with creditor := buyer} = some d at h
    cases h
    exact .inTime (Or.inr rfl)

example :
    let promise := {surety with debtor := loan.debtor,creditor := loan.creditor,scope := .specified loan.id}
    let exposure := fun day => (creditPart.principalCover (t day 18) promise
      (Surety.loanDebt loan .binding {} day []) []).map fun c => (c.callable .original,c.callable .assignee)
    let accrued := InterestForUse.accrueDays 0 5 (fun day =>
      InterestForUse.interestOnDay (loan.position day).balance (.revised (some .agreement)) (calendar day))
    (loan.position 6).due = 0 ∧ (loan.position 6).balance = 10000 ∧
    (accrued.map fun a => a.quote .one .exact) = .ok (.ok acc.units) ∧
    exposure 6 = .ok (0,0) ∧ exposure 10 = .ok (5000,4000) ∧
    income creditPart .followsPrincipal = .ok (.ok 12,.ok 8) ∧
    credit.relatedShares (component .independentGuarantee 5000) = .error .independentGuarantee := by
  repeat' first | apply And.intro | rfl

example :
    let trade := supply {pickup with partialAssignmentRestricted := true}
    let informed := {trade with proposal := {trade.proposal with knewOrShouldKnow := true}}
    let invalid := {informed with proposal := {informed.proposal with annulledOnDebtorSuit := true}}
    (trade.atTime (t 7 9)).map Account.finding = .ok .passed ∧
    (informed.atTime (t 7 9)).map Account.finding = .ok (.challengeable .former382) ∧
    (invalid.atTime (t 7 9)).map Account.finding = .ok (.annulled .former382) ∧
    balances invalid (t 7 9) = .ok ((100,0),0,0,0,0) ∧
    balances {splitLease with scope := {splitLease.scope with partialAssignmentRestricted := true}} (t 7 9) =
      .ok ((6000,4000),0,0,0,0) := by repeat' first | apply And.intro | rfl

end Obligations.ClaimScopeExamples
