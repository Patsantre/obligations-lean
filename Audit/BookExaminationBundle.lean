import Audit.BookExaminationScan
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

variable [DecidableEq K] [DecidableEq P]
variable (raw : Filing K P) (t : Moment) (b : BundleValue K P)

def alternatives (xs : List Arrival) :=
  ∀ x ∈ xs, uncertain t (raw.additions.filter raw.related) x

theorem fixed (ok : bundle raw t = .ok b) :
    possible b = actual b ↔
      ∀ x, uncertain t (raw.additions.filter raw.related) x → below x (actual b) := by
  rw [engine] at ok
  unfold model at ok
  cases a : raw.requestArrival (.atMoment t) with
  | error => simp [a,Except.mapError,bind,Except.bind] at ok
  | ok first =>
    simp only [a,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
    cases e : run t (raw.additions.filter raw.related) ⟨first,[],first,false⟩ with
    | error => simp [e] at ok
    | ok r =>
      simp [e] at ok
      subst b
      obtain ⟨u,v⟩ := boundaries _ _ _ _ r.fst e
      exact v.trans (and_iff_right (u (idem _)))

theorem robust (ok : bundle raw t = .ok b) :
    possible b = actual b ↔
      ∀ xs, alternatives raw t xs → finish (actual b) xs = actual b := by
  rw [fixed raw t b ok]
  constructor
  · intro h xs sub
    exact (fixed_iff ..).mpr fun x m => h x (sub x m)
  intro h x hx
  have one : alternatives raw t [x] := by
    intro y hy
    simp at hy
    subst y; exact hx
  exact h [x] one

end Obligations.Audit.BookExamination
