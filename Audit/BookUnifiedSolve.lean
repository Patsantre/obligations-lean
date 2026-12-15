import Audit.BookUnifiedConflict
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def solve (xs : List Point) : Option Int :=
  if xs.all (fun r => decide (r.reimbursed ≤ 420)) && check (anchors 450 50 xs)
    then some (answer xs) else none

variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)

theorem greatest (xs : List Point) (d : Int)
    (ok : joint mode part objected intact yes seq xs d) : d ≤ answer xs := by
  obtain ⟨plan,_,_,_,f,⟨a,h,_⟩,eq⟩ := ok
  have limits := (BookCoercion.verified_exact ..).mp plan
  have low := lower_min _ f a h 420
  change f 420 = (50-d).toNat at eq
  have hb : ((50-d).toNat : Int) = 50-d := Int.toNat_of_nonneg (by omega)
  unfold answer
  omega

theorem solve_spec (xs : List Point) :
    match solve xs with
    | some d => joint mode part objected intact yes seq xs d ∧
        ∀ x, joint mode part objected intact yes seq xs x → x ≤ d
    | none => (¬ ∃ d, joint mode part objected intact yes seq xs d) ∧ defect xs := by
  unfold solve
  have criterion : (xs.all (fun r => decide (r.reimbursed ≤ 420)) && check (anchors 450 50 xs)) = true ↔ validHistory xs := by
    simp [validHistory,List.all_eq_true,check_iff]
  by_cases v : validHistory xs
  · rw [if_pos (criterion.mpr v)]
    exact ⟨construct mode part objected intact yes seq xs v,
      greatest mode part objected intact yes seq xs⟩
  · rw [if_neg (fun h => v (criterion.mp h))]
    have bad : ¬ ∃ d, joint mode part objected intact yes seq xs d :=
      fun h => v ((complete ..).mp h)
    exact ⟨bad,(detects xs).mp ((impossible ..).mpr bad)⟩
end Obligations.Audit.BookUnified
