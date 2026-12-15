import Audit.BookStrictTests
namespace Obligations.Audit.BookStrict
open AssignedSetoff
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (x : Input P)

theorem later_receipt (t : Moment) (h : x.basis.before t = true)
    (opened : x.counter.case.schedule.opens = x.basis)
    (term : x.notice.active.term = .onDemand none) :
    strict x (some t) = strict x none := by
  have reverse : t.before x.basis = false := by simp [Moment.before] at *; omega
  simp [strict,recorded,postAtBoundary,eligible,opened,term,
    ClaimTransfer.Defences.survives,Option.any,h,reverse]

theorem intermediate (lo hi t : Moment)
    (opened : x.counter.case.schedule.opens = x.basis)
    (term : x.notice.active.term = .onDemand none)
    (left : t.before lo = false) (right : hi.before t = false) :
    strict x (some t) = strict x (some lo) ∨ strict x (some t) = strict x (some hi) := by
  cases h : x.basis.before t with
  | false =>
    have l : x.basis.before lo = false := by simp [Moment.before] at *; omega
    left
    simp [strict,Option.any,h,l]
  | true =>
    have r : x.basis.before hi = true := by simp [Moment.before] at *; omega
    right
    rw [later_receipt _ t h opened term,later_receipt _ hi r opened term]

theorem all_dates (lo hi : Moment) (ordered : hi.before lo = false)
    (opened : x.counter.case.schedule.opens = x.basis)
    (term : x.notice.active.term = .onDemand none)
    (a b : Setoff.Result P) (early : strict x (some lo) = .ok a)
    (late : strict x (some hi) = .ok b) (initial : lawful x x.prior) :
    review x ⟨some hi,some lo⟩ initial = .ok b ↔
      ∀ t, t.before lo = false → hi.before t = false →
        ∃ out, strict x (some t) = .ok out ∧ out.entries = b.entries := by
  rw [review_exact x ⟨some hi,some lo⟩ b a late early initial]
  constructor
  · intro test t left right
    have e : a.entries = b.entries := by split at test <;> first | assumption | contradiction
    rcases intermediate x lo hi t opened term left right with eq | eq
    · exact ⟨a,eq.trans early,e⟩
    exact ⟨b,eq.trans late,rfl⟩
  · intro full
    obtain ⟨out,h,entries⟩ := full lo (by simp [Moment.before]) ordered
    have eq := Except.ok.inj (early.symm.trans h)
    subst out
    rw [if_pos entries]
end Obligations.Audit.BookStrict
