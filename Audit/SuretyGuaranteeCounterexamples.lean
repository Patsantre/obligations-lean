import Obligations.CoSurety
import Obligations.SuretyLifecycle
import Obligations.BeneficiaryLiability
import Obligations.GuaranteeReview
import Obligations.GuaranteePresentationExamples

/-! Проверки исправлений по итогам аудита версии faf45cd. Примеры используют
публичные расчёты поручительства и независимой гарантии. -/
namespace Obligations.Audit.SuretyGuarantee

private def atDay (d : Nat) (ordinal := 0) : Surety.Moment := ⟨d, ordinal⟩

section
open Surety PluralObligation

private def parties : Parties Nat 2 :=
  ⟨by decide, Fin.val, fun _ _ h => Fin.ext h, 2, fun i => Nat.ne_of_lt i.isLt⟩

/-- Сопоручители 0 и 1 участвуют поровну. Кредитор 2, заёмщик 3. -/
theorem coSuretyPaysEntireRemainder :
    let start := JointAccount.start (JointCoverage.whole (n := 2) (face := 100))
    let settled := (start.post (.debtor 1) 20).post (.surety 0) 80
    let smaller := (JointAccount.start (JointCoverage.whole (n := 2) (face := 80))).post (.surety 0) 80
    settled.creditorClaims parties 3 1 = (none, none) ∧
    settled.contribution (Division.equal 2 50) parties 0 1 0 = .ok (some ⟨1, 0, .perform 40⟩) ∧
    settled.contribution (Division.equal 2 50) parties 0 1 15 = .ok (some ⟨1, 0, .perform 25⟩) ∧
    settled.contribution (Division.equal 2 50) parties 0 0 0 = .ok none ∧
    smaller.creditorClaims parties 3 1 = (none, none) ∧
    smaller.contribution (Division.equal 2 40) parties 0 1 0 = .ok (some ⟨1, 0, .perform 40⟩) := by
  repeat' first | apply And.intro | rfl
theorem contributionFollowsAgreedShare :
    let start := JointAccount.start (JointCoverage.whole (n := 2) (face := 100))
    let unequal : Division 2 100 := ⟨fun i => if i = 0 then 25 else 75, by decide⟩
    let settled := (start.post (.debtor 0) 20).post (.surety 0) 80
    let odd := (start.post (.debtor 0) 19).post (.surety 0) 81
    settled.contribution unequal parties 0 1 0 = .ok (some ⟨1, 0, .perform 60⟩) ∧
    settled.contribution unequal parties 0 1 60 = .ok none ∧
    odd.contribution (Division.equal 2 50) parties 0 1 0 = .error "Нужен порядок распределения остатка" := by
  repeat' first | apply And.intro | rfl

end

section
open Surety Deadline Change Lifecycle

private def opening : Date := ⟨1, 1, 1, by decide⟩
private def due : Date := ⟨1, 1, 5, by decide⟩
private def loanFile : RecoveryFile String String := {
  terms := {
    id := "П", debtor := "заёмщик", creditor := "банк", surety := "поручитель",
    formation := .writtenAgreement, scope := .specified "заём", effectiveFrom := opening.serial}
  loan := ⟨"заём", "заёмщик", "банк", opening.serial, 100, [⟨due.serial, 100⟩], by decide, []⟩
}
private def instalment : Tranche := {
  number := 1, initial := ⟨100, 0, .fixed due⟩, interestThrough := opening.serial
}
private def ended := EndEvent.debtorLiquidated (atDay 10)

private def compactClaim (n : Nat) (f := loanFile) :=
  let filing : Filing String String := ⟨"заём", "П", "банк", "поручитель", atDay 8, .court, n⟩
  (creditorClaims f 12 ended [filing]).map CreditorClaims.onSurety

private def detailedClaim (n : Nat) (f := loanFile) (tranches := [instalment])
    (allocation : Nat → List (Nat × Nat) := fun _ => []) := do
  let l ← fromFile f opening opening tranches allocation
  let filing : Submission String String :=
    ⟨"заём", "П", "банк", "поручитель", 1, .principal, ⟨0, n⟩, 8, .ordinary .court, none⟩
  let r ← ({l with endEvent := ended, filings := [filing]}).claims 12
  return (r.onSurety, r.unresolved)

theorem partialSuitBeforeLiquidation :
    compactClaim 40 = .ok (some ⟨"поручитель", "банк", .perform 40⟩) ∧
    detailedClaim 40 = .ok (some ⟨"поручитель", "банк", .perform 40⟩, 0) ∧
    compactClaim 100 = .ok (some ⟨"поручитель", "банк", .perform 100⟩) ∧
    detailedClaim 100 = .ok (some ⟨"поручитель", "банк", .perform 100⟩, 0) := by
  repeat' first | apply And.intro | rfl
private def nextDue : Date := ⟨1, 1, 6, by decide⟩
private def splitLoan : RecoveryFile String String := {loanFile with
  loan := ⟨"заём", "заёмщик", "банк", opening.serial, 80,
    [⟨due.serial, 40⟩, ⟨nextDue.serial, 40⟩], by decide, [⟨9, 40⟩]⟩}
private def halves : List Tranche :=
  [{instalment with initial := ⟨40, 0, .fixed due⟩},
   {instalment with number := 2, initial := ⟨40, 0, .fixed nextDue⟩}]

/-- Иск по первому взносу. На следующий день должник платит 40.
Сравниваем оплату предмета иска с оплатой второго взноса. -/
theorem paidInstalmentCannotPreserveUnclaimedInstalment :
    compactClaim 40 splitLoan = .error .filingScopeUnresolved ∧
    compactClaim 80 splitLoan = .ok (some ⟨"поручитель", "банк", .perform 40⟩) ∧
    detailedClaim 40 splitLoan halves (fun _ => [(1, 40)]) = .ok (none, 0) ∧
    detailedClaim 40 splitLoan halves (fun _ => [(2, 40)]) =
      .ok (some ⟨"поручитель", "банк", .perform 40⟩, 0) := by
  repeat' first | apply And.intro | rfl

end

section
open IndependentGuarantee Presentation Variation
open GuaranteePresentationExamples (file policy claim)

private def extra (included : Option Bool) (annexes : List (Annex String)) : Filing String String :=
  {claim with additions := [{claim.main with
    annexes, inventoryKnown := true, sent := atDay 24, delivery := .received (atDay 25), accompaniesRequest := included}]}

private def reviewDates (filing : Filing String String) :=
  (Examination.schedule (file policy filing) "Т" (atDay 26)).map fun s =>
    match s with
    | .running received w => some (received.day, w.first, w.last)
    | _ => none

/-- Опись дополнительного конверта установлена. Основное письмо содержало
требование и все обязательные документы уже к 23-му дню. -/
theorem emptyEnvelopePreservesReviewPeriod :
    reviewDates claim = .ok (some (23, 24, 28)) ∧
    reviewDates (extra (some false) []) = .ok (some (23, 24, 28)) ∧
    reviewDates (extra none []) = .ok (some (23, 24, 28)) ∧
    reviewDates (extra (some true) []) = .ok (some (23, 24, 28)) ∧
    reviewDates (extra (some true) [⟨"дополнение", .copy, some true, []⟩]) = .ok (some (25, 26, 30)) ∧
    (file policy (extra none [])).filingStatus "Т" (atDay 26) =
      .ok (.complete (atDay 20 17) (atDay 23 10)) := by
  repeat' first | apply And.intro | rfl

/-- Будущее отправление с реальным документом ещё не входит в предъявленный
комплект. Неизвестная опись уже полученного конверта сохраняет неопределённость. -/
theorem reviewUsesEvidenceAvailableOnDate :
    let annex : Annex String := ⟨"дополнение", .copy, some true, []⟩
    let later := extra (some true) [annex]
    let future := {later with additions := later.additions.map fun p =>
      {p with sent := atDay 27, delivery := .received (atDay 28)}}
    let incompleteInventory := fun linked docs =>
      let f := extra linked docs
      {f with additions := f.additions.map fun p => {p with inventoryKnown := false}}
    reviewDates future = reviewDates claim ∧
    reviewDates (incompleteInventory none []) = .error .enclosuresUnproved ∧
    reviewDates (incompleteInventory (some true) []) = .error .enclosuresUnproved ∧
    reviewDates (incompleteInventory (some true) [annex]) = .ok (some (25, 26, 30)) := by
  repeat' first | apply And.intro | rfl

private def second : Filing String String :=
  {claim with main := {claim.main with demand := "Т2"}, requested := 5000}
private def paid : File String String :=
  let f := file policy claim
  let wire := fun id day amount =>
    (⟨"Г", id, "банк", "покупатель", .money "RUB", day, amount⟩ : Receipt String String)
  {f with caseData := {f.caseData with
    filings := some [claim, second], receipts := [wire "Т" 24 30000, wire "Т2" 25 5000], paymentOrder := fun _ => some 10}}
private def reimburse (id : String) (dedicated : Nat) : Recourse String String := {
  demands := [⟨claim.demandAt (atDay 20 17), 17⟩, ⟨second.demandAt (atDay 20 17), 17⟩]
  credits := some [("перевод", ⟨atDay 28, .principal, some id, dedicated⟩)]
}
private def recovery (r : Recourse String String) :=
  (paid.recovery r (atDay 30)).map fun b => (b.regular, b.onPrincipal)
private def bankClaim (n : Nat) :=
  Money.paymentDuty "поставщик" "банк" (Transfer.mk (.money "RUB")) n
private def loss (r : Recourse String String) :=
  let dispute : BeneficiaryLiability.Dossier String String := {
    guarantee := "Г", demand := "Т", respondent := "покупатель", findings := [⟨atDay 27, [.unjustifiedDemand], some 0⟩]}
  (BeneficiaryLiability.assess paid r dispute (atDay 30)).map fun a => (a.toGuarantor, a.toPrincipal)
private def damages (recipient : String) (n : Nat) :=
  Money.paymentDuty "покупатель" recipient (Transfer.mk (.money "RUB")) n

/-- Оба требования и обе выплаты реальны. Назначение перевода на 10 000
меняется между расходами в 30 000 и 5 000. -/
theorem designatedReimbursementStaysWithDemand :
    recovery (reimburse "Т" 10000) = .ok (35000, bankClaim 25000) ∧
    recovery (reimburse "Т2" 10000) = .error .repaymentAllocation ∧
    loss (reimburse "Т" 10000) = .ok (damages "банк" 20000, damages "поставщик" 10000) ∧
    loss (reimburse "Т2" 10000) = .error .reimbursement ∧
    recovery (reimburse "Т2" 5000) = .ok (35000, bankClaim 30000) ∧
    loss (reimburse "Т2" 5000) = .ok (damages "банк" 30000, none) := by
  repeat' first | apply And.intro | rfl
/-- Учитывается остаток на момент каждого перевода. Совпадающие ключи одной
проводки уже свёрнуты в returnsThrough. В общей сумме можно учесть безымянный
перевод, даже когда есть несколько требований. -/
theorem repaymentChecksBalanceAtEachTransfer :
    let a := reimburse "Т2" 0
    let row := fun key day dest amount =>
      ((key, ⟨atDay day, .principal, dest, amount⟩) : String × Reimbursement String)
    let first := row "1" 27 (some "Т2") 3000
    let unnamed := row "2" 28 none 3000
    recovery {a with credits := some [first, first]} = .ok (35000, bankClaim 32000) ∧
    recovery {a with credits := some [first, row "2" 28 (some "Т2") 3000]} = .error .repaymentAllocation ∧
    recovery {a with credits := some [row "1" 24 (some "Т2") 1000]} = .error .repaymentAllocation ∧
    recovery {a with credits := some [unnamed, first]} = .ok (35000, bankClaim 29000) ∧
    recovery {a with credits := some [row "1" 27 (some "Т2") 5000, row "2" 27 (some "Т") 5000]} =
      .ok (35000, bankClaim 25000) := by
  repeat' first | apply And.intro | rfl

end
end Obligations.Audit.SuretyGuarantee
