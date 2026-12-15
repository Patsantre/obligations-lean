import Audit.BookPauseRoute
namespace Obligations.Audit.BookPause
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
variable {K P : Type}

variable [DecidableEq K]
def substantiated (r : Examination.Report K P) : Explanation K → Prop
  | .statutory reason => reason ∈ r.refusalReasons
  | _ => False

theorem confirmed (r : Examination.Report K P) (xs : List (Explanation K)) :
    checkExplanation r xs = .confirmed ↔ ∃ x ∈ xs, substantiated r x := by
  let citation := fun e : Explanation K => match e with
    | .statutory why => r.refusalReasons.contains why
    | _ => false
  have eq : (∃ x ∈ xs, substantiated r x) ↔ xs.any citation = true := by
    rw [List.any_eq_true]
    apply exists_congr
    intro x
    cases x <;> simp [substantiated,citation,BookAutonomy.membership]
  rw [eq]
  unfold checkExplanation
  dsimp only [citation]
  split
  · next h => exact iff_of_true rfl h
  next no => split <;> exact iff_of_false (by simp) no

theorem suspicion_only (r : Examination.Report K P) (xs : List (Suspicion K)) :
    checkExplanation r (xs.map .suspicion) = .unsupported := by
  simp [checkExplanation,List.any_eq_true,List.mem_map]
  split <;> simp_all
  next h => obtain ⟨_,⟨_,_,rfl⟩,bad⟩ := h; contradiction

theorem notice_deadline (s : Service K P) (last : Nat) (t : Moment)
    (period : s.reviewDeadline = some last) (h : t.before s.triggered = false) :
    s.timeliness t = .timely ↔
      ∃ u, s.completeAt = some u ∧ Variation.byTime u t = true ∧ u.day ≤ last := by
  cases e : s.completeAt with
  | none => simp [Service.timeliness,period,h,e,Option.filter]; split <;> simp
  | some u =>
    cases a : Variation.byTime u t <;>
      simp [Service.timeliness,period,h,e,Option.filter,a] <;> split <;> simp_all

end Obligations.Audit.BookPause
