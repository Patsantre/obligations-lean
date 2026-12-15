import Audit.BookReleaseForced
namespace Obligations.Audit.BookRelease
open IndependentGuarantee IndependentGuarantee.Termination
open Surety (Moment)
variable {K P : Type}

def may (events : List Fact) (p : Ground → Bool) :=
  ∃ (o : Order) (f : Fact), initial events f o ∧ p f.ground = true

theorem may_iff (events : List Fact) (p : Ground → Bool) :
    (firstEvents events).any (fun f => p f.ground) = true ↔ may events p := by
  simp only [List.any_eq_true,possible,may]
  constructor
  · rintro ⟨f,⟨o,h⟩,k⟩
    exact ⟨o,f,h,k⟩
  rintro ⟨o,f,h,k⟩
  exact ⟨f,⟨o,h⟩,k⟩

theorem statutory (events : List Fact) :
    (firstEvents events).all (fun f => f.ground = .other) = true ↔
      ¬may events (fun g => g != .other) := by
  rw [← may_iff]
  simp [List.all_eq_true,List.any_eq_true]

theorem mixed [DecidableEq K] [DecidableEq P] (r : Termination.Report K P)
    (same : r.first = firstEvents r.events)
    (stat : may r.events (fun g => g != .other))
    (other : may r.events (fun g => g == .other))
    (ks : List (Knowledge K P)) (ns : List (Notice K P)) (last : Option Moment) :
    r.notice ks ns last = .ok .basisUncertain := by
  have na : r.first.all (fun f => f.ground = .other) = false := by
    rw [same]
    cases e : (firstEvents r.events).all (fun f => f.ground = .other)
    · rfl
    exact False.elim ((statutory ..).mp e stat)
  have yes : r.first.any (fun f => f.ground = .other) = true := by
    rw [same]
    simpa [List.any_eq_true] using (may_iff ..).mpr other
  obtain ⟨o,f,⟨m,_⟩,test⟩ := stat
  have mem : f ∈ r.events.filter (fun f => f.ground != .other) := List.mem_filter.mpr (show f ∈ r.events ∧ (f.ground != .other) = true from ⟨m,test⟩)
  have nz : (r.events.filter (fun f => f.ground != .other)).isEmpty = false := by
    cases e : r.events.filter (fun f => f.ground != .other)
    · rw [e] at mem; contradiction
    rfl
  simp [Report.notice,nz,na,yes,pure,Except.pure,bind,Except.bind]

end Obligations.Audit.BookRelease
