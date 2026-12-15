import Audit.BookChronologyLive
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
open Paragraphs RegistryIdentity BookReadings
variable (a b : Nat) (cut : Moment) (day amount : Nat)
local notation "s₀" => base p out a b cut day amount
local notation "L" => live p out a b cut day amount
variable (xs : Lawsuits Id Party) (r : Profile)

def histories (u : Assessment (Lawsuits Id Party) Unit) := u = stamp cut day u.history

def accepted (o : Sheet) :=
  common (refs s₀) (data _ L) (assess (stamp cut day xs) r) o

theorem identical (o : Sheet) :
    accepted p out a b cut day amount xs r o ↔
      possible (stages p out a b cut day amount (summaryOf out cut day xs)) r o := by
  unfold accepted
  rw [live_exact,range_exact]
  exact Iff.rfl

theorem checked (ordered : b ≤ a) : validAt (refs s₀) L (stamp cut day xs) r := by
  obtain ⟨e₁,e₂⟩ := recorded p out a b cut day amount xs r
  intro i _
  constructor
  · cases i
    · change repeatModel.admissible (inputs (refs s₀) (data _ L) (assess (stamp cut day xs) r) (index (refs s₀) false))
      rw [e₁]
      exact ordered
    · change filingModel.admissible (inputs (refs s₀) (data _ L) (assess (stamp cut day xs) r) (index (refs s₀) true))
      rw [e₂]
      exact (summary_ok out cut day xs).2
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

variable (run : p.post = .ok out) (before : due p p.opening = .ok a)
  (after : due p (first p) = .ok b) (ordered : b ≤ a)

theorem all_lists :
    works (refs s₀) L (histories cut day) r := by
  refine ⟨fun u h => ?_,?_⟩
  · rw [show u = stamp cut day u.history from h]
    exact checked p out a b cut day amount _ r ordered
  apply (RegistryIdentity.joint_iff _ _ _).mpr
  rintro ⟨xs,c,k,profile⟩ ⟨h,e⟩
  change profile = r at e
  subst profile
  change Assessment.mk xs c k () = stamp cut day xs at h
  cases h
  let t := summaryOf out cut day xs
  have valid := (endpoints cut day amount t (summary_ok out cut day xs).2).1
  obtain ⟨x,wx⟩ := repeat_realizable (pair p a b) ordered
  have eq : x = split s₀ := (repeat_iff (pair p a b).history ordered _).mp wx.1
  have same := (same_entry p out a b cut day amount run before after ⟨0,0,0⟩).1
  exact ⟨_,(live_exact p out a b cut day amount xs r _).mpr
    ⟨x,_,wx,valid,eq.symm ▸ same,rfl⟩⟩

end Obligations.Audit.BookChronology
