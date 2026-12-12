import Audit.ReturnRegister
import Audit.CoverExposure

namespace Obligations.Audit.ReturnExposure
open Consistency Composition IndependentGuarantee Variation BeneficiaryLiability
open ReturnCapacity ReturnRegister
variable {K P : Type} [DecidableEq K]

def paid (ls : List (RecoveryLine K)) (t : Moment) (k : K) :=
  tally RecoveryLine.atTime (fun r => if r.demand = k then r.paid else 0) ls t

theorem limit (bs : List (PaymentBasis K P)) (t : Moment) (k : K) :
    gross (bs.map PaymentBasis.line) t k ≤ paid (bs.map PaymentBasis.line) t k := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have bound : b.line.reimbursable ≤ b.line.paid := by
      have le := CoverExposure.bound (TraceCover.payment b)
      have e : CoverExposure.assessed (TraceCover.payment b) = b.parts :=
        ((GuaranteeCoverConsistency.split_iff _ _).mp (TraceCover.split b)).symm
      have q : (TraceCover.payment b).paid = b.receipt.quantity := by
        unfold TraceCover.payment
        split <;> rfl
      unfold CoverExposure.limit at le
      rw [e,q] at le
      exact le
    simp only [gross,paid,tally,List.map,List.foldr] at ih ⊢
    split
    · exact ih
    apply Nat.add_le_add _ ih
    split
    · exact bound
    · exact Nat.le_refl _

def part {α : Type} (row : α → Row K) (v : α → Nat) (xs : List α) (t : Moment)
    (who : Reimburser) := tally (fun x => (row x).atTime)
      (fun x => if (row x).payer = who then v x else 0) xs t

theorem partition {α : Type} (row : α → Row K) (v : α → Nat) (xs : List α) (t : Moment) :
    part row v xs t .principal + part row v xs t .surety =
    tally (fun x => (row x).atTime) v xs t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (row x).payer <;> cases e : t.before (row x).atTime <;>
      simp [part,tally,h,e] at ih ⊢ <;> omega

variable (tr : RecoveryTrace K P) (ps : List (Posting K))

def returned (t : Moment) (k : K) (who : Reimburser) :=
  part id (fun r => if r.demand = some k then r.amount else 0) tr.credits t who +
  part Posting.row (fun p => p.share k) ps t who

def pockets (t : Moment) (k : K) : Shares :=
  let p := returned tr ps t k .principal
  let s := returned tr ps t k .surety
  ⟨paid tr.result.outlays t k - p - s,p,s⟩

theorem balance (h : Legal tr.result.outlays tr.credits ps) (t : Moment) (k : K) :
    (pockets tr ps t k).total = paid tr.result.outlays t k := by
  have l : direct tr.credits t k + used ps t k ≤ paid tr.result.outlays t k :=
    Nat.le_trans (h.2 t k) (limit tr.payments t k)
  have e : returned tr ps t k .principal + returned tr ps t k .surety =
      direct tr.credits t k + used ps t k := by
    unfold returned
    rw [Nat.add_add_add_comm,partition,partition]
    rfl
  simp only [pockets,Shares.total]
  omega

def assessment (known t : Moment) (k : K) (after anyway : Nat) :
    Assessment GuaranteeLossConsistency.History Unit :=
  ⟨⟨pockets tr ps t k,min after (paid tr.result.outlays t k - anyway),none⟩,t,known,()⟩

theorem joint (known : Moment) :
    review tr.result.outlays tr.credits = true ↔
      ∃ posts, Legal tr.result.outlays tr.credits posts ∧
        (∀ b ∈ tr.payments, Witness GuaranteeCoverConsistency.model
          ⟨TraceCover.payment b,b.atTime,known,()⟩ (TraceCover.answer b)) ∧
        ∀ t k after anyway, ∃ s, Witness GuaranteeLossConsistency.model
          (assessment tr posts known t k after anyway) s := by
  constructor
  · intro ok
    have h := sound _ _ ok
    refine ⟨_,h,fun b m => ((TraceCover.allRows tr known).2 b m).1,?_⟩
    intro t k after anyway
    apply GuaranteeLossConsistency.loss_realizable
    refine ⟨?_,fun _ e => nomatch e⟩
    change min after (paid tr.result.outlays t k - anyway) ≤ (pockets tr _ t k).total
    rw [balance tr _ h]
    omega
  · rintro ⟨p,h,_⟩
    exact complete _ _ p h

end Obligations.Audit.ReturnExposure
