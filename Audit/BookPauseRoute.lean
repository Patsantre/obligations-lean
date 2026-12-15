import Audit.BookPauseAuthority
namespace Obligations.Audit.BookPause
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
variable {K P : Type}

variable (r : Examination.Report K P) (s : Suspension K)
theorem refusal (v : Option (Suspension K)) (xs : List (Variation.RefusalReason K)) :
    disposition r v = .refuse xs ↔ r.refusalReasons = xs ∧ xs ≠ [] := by
  cases h : r.refusalReasons with
  | cons a rest => simp [disposition,h,Id.run,List.isEmpty]; intro eq; subst xs; simp
  | nil =>
    cases d : r.outstanding with
    | none => simp [disposition,h,d,Id.run,List.isEmpty]; exact Eq.symm
    | some c =>
      cases v with
      | none => simp [disposition,h,d,Id.run,List.isEmpty]; exact Eq.symm
      | some z =>
        simp [disposition,h,d,Id.run,List.isEmpty]
        repeat' first | split | simp_all

theorem paused (claim : Obligation P (Transfer K)) (t : Moment)
    (clear : r.refusalReasons = []) (due : r.outstanding = some claim) :
    disposition r (some s) = .suspended claim t ↔ s.authority r.asOf = .justified ∧
      (if s.actualEnd.before s.act.cap then s.actualEnd else s.act.cap) = t := by
  by_cases pre : r.asOf.before s.act.start = true
  · simp [disposition,clear,due,Id.run,List.isEmpty,pre,justified,Variation.byTime]
  by_cases active : gate s r.asOf = true
  · have act := Bool.and_eq_true _ _ |>.mp active
    cases a : s.authority r.asOf <;> simp [disposition,clear,due,Id.run,List.isEmpty,pre,act.1,act.2,a]
  have no := authority s r.asOf
  rw [if_neg active] at no
  unfold gate at active
  simp [disposition,clear,due,Id.run,List.isEmpty,pre,no,active]
  repeat' first | split | simp_all

end Obligations.Audit.BookPause
