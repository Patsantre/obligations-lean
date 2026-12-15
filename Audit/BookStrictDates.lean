import Audit.BookStrictJournal
namespace Obligations.Audit.BookStrict
open AssignedSetoff
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ClaimTransfer.Defences (NoticeDates)
variable (x : Input P) (h : lawful x x.prior)

def certifiedAt (t : Option Moment) (valid : lawful x x.prior) :=
  AssignedSetoff.certified (strict x t) (lawful x) (preservation x valid t)

def review (dates : NoticeDates) (valid : lawful x x.prior) :=
  (compareDates dates (fun t => certifiedAt x t valid)).map Subtype.val

theorem dated (t : Option Moment) (r : Setoff.Result P) (good : strict x t = .ok r)
    (valid : lawful x x.prior) :
    certifiedAt x t valid = .ok ⟨r,preservation x valid t r good⟩ := by
  have aux (z : Except Issue (Setoff.Result P)) (f : ∀ v, z = .ok v → lawful x v)
      (e : z = .ok r) : AssignedSetoff.certified z (lawful x) f = .ok ⟨r,f r e⟩ := by
    subst z
    rfl
  exact aux _ (preservation x valid t) good

theorem review_exact (dates : NoticeDates) (a b : Setoff.Result P)
    (one : strict x dates.certain = .ok a)
    (two : strict x dates.earliestPossible = .ok b) (valid : lawful x x.prior) :
    review x dates valid = if b.entries = a.entries then .ok a else .error (.notice .delivery) := by
  by_cases eq : dates.earliestPossible = dates.certain
  · rw [eq,one] at two
    cases two
    simp [review,compareDates,eq,dated x _ _ one valid,bind,Except.bind,pure,Except.pure,Except.map]
  · simp [review,compareDates,eq,dated x _ _ one valid,dated x _ _ two valid,
      bind,Except.bind,pure,Except.pure,Except.map]
    by_cases same : b.entries = a.entries <;> simp [same]
end Obligations.Audit.BookStrict
