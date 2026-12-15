import Audit.BookAwardEvidence
import Audit.BookAwardStages
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
local notation "A" => awardDue e cash k
local notation "J" => junior e cash

open ClaimTransfer Priority Consistency Composition BookSuretyPayment BookChronology

theorem missing_iff (out : Except Priority.Problem (Option (Bargain.Position String String Unit))) :
    needsProof out = true ↔ out = .error .debtorEvidence := by
  cases out with
  | ok x => simp [needsProof]
  | error e => cases e <;> simp [needsProof]

def evidenceGap (d : Distribution) :=
  let review := reviewWithoutCredit d
  review [] = .error .debtorEvidence ∧
  review [ruling 0,ruling 150] = .error .debtorEvidence ∧
  review [ruling 151] = .error .debtorEvidence ∧
  review [relies] = .error .debtorEvidence

def receiptFacts (d : Distribution) :=
  riskFromReceipt d = .ok (some (earnedRisk d)) ∧ evidenceGap d

theorem receiptRead (d : Distribution) (test : checkEvidence (faceAmount d) = true) :
    receiptFacts d := by
  have same : riskFromReceipt (sample (faceAmount d)) = riskFromReceipt d := by
    unfold riskFromReceipt
    rw [capRace]
  have risk : earnedRisk (sample (faceAmount d)) = earnedRisk d := by
    have eq : faceAmount (sample (faceAmount d)) = faceAmount d := by
      change min 600 (min 600 d.remaining.surety) = min 600 d.remaining.surety
      omega
    unfold earnedRisk
    rw [eq]
  have report : reviewWithoutCredit (sample (faceAmount d)) = reviewWithoutCredit d := by
    unfold reviewWithoutCredit
    rw [capRace]
  simp only [checkEvidence,same,risk,report,Bool.and_eq_true,missing_iff] at test
  obtain ⟨⟨⟨⟨read,a⟩,b⟩,c⟩,f⟩ := test
  refine ⟨?_,a,b,c,f⟩
  cases hr : riskFromReceipt d with
  | error _ => rw [hr] at read; contradiction
  | ok x =>
    cases x with
    | none => rw [hr] at read; contradiction
    | some x =>
      rw [hr] at read
      exact congrArg (fun y => Except.ok (some y)) (of_decide_eq_true read)

theorem gapFor (proof : span checkEvidence 1 601) (live : J < 1000) : receiptFacts D := by
  have b := (amounts e cash).2.1
  apply receiptRead
  apply proof
  · unfold faceAmount; omega
  unfold faceAmount; omega

theorem riskAgreement (d : Distribution) (acct : BookFill.Collection String String d)
    (title : TitleOK limited d provedIV endDate enteredIV acct) (fact : receiptFacts d) :
    riskFromReceipt d = riskValue limited d provedIV endDate enteredIV ∧
    Witness (AssignmentRiskConsistency.model String String Unit)
      (riskAt limited d provedIV endDate enteredIV) (earnedRisk d) := by
  let h := (riskAt limited d provedIV endDate enteredIV).history
  have value : riskValue limited d provedIV endDate enteredIV = .ok (some (earnedRisk d)) :=
    AssignmentRiskConsistency.payment_risk h enteredIV.paidOn endDate title.risk
  obtain ⟨out,w⟩ := AssignmentRiskConsistency.risk_realizable _ title.risk
  have eq := risk_result limited d provedIV endDate enteredIV w
  have ident := Option.some.inj (Except.ok.inj (eq.symm.trans value))
  exact ⟨fact.1.trans value.symm,ident ▸ w⟩

theorem riskRow {X : Type} (V : X → Type) (terms : BookReadings.Terms)
    (xs : Lawsuits String String) (r : BookReadings.Profile) (o : Full (titleFields String String V))
    (d : Distribution) (acct : BookFill.Collection String String d)
    (deal : ResaleOK limited d provedIV 5 endDate) (title : TitleOK limited d provedIV endDate enteredIV acct)
    (fact : receiptFacts d) :
    fits (titleItem limited d provedIV 5 endDate enteredIV acct V .risk) terms xs r o ↔
      titleAt o .risk = riskFromReceipt d ∧ recordedIV o .assignment = assignedValue d provedIV := by
  rw [title_fit _ _ _ _ _ _ _ _ _ _ _ deal title,(riskAgreement d acct title fact).1]
  change (_ ∧ ∀ a, some (assignedValue d provedIV) = some a → recordedIV o .assignment = a) ↔ _
  simp [titleLedger]

end Obligations.Audit.BookEarlySale
