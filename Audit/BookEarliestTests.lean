import Audit.BookEarliestOrder
namespace Obligations.Audit.BookEarliest
open Damages.IndividualDelivery
open Surety (Moment)
variable {I : Type}

variable (xs : List I) (lo hi : I → Moment)
theorem common (x : I) (m : x ∈ xs) (ok : ∀ i ∈ xs, le (lo i) (hi i)) :
    ∃ v, valid xs lo hi v ∧ ∀ y, y ∈ creationCandidates xs lo hi ↔ first xs v y := by
  obtain ⟨i,u,l⟩ := minimum xs hi x m
  let v := fun j => ClaimTransfer.Future.later (lo j) (hi i)
  have good : valid xs lo hi v := by
    intro j n
    have a := ok j n
    have b := l j n
    simp only [v,ClaimTransfer.Future.later]
    split <;> simp [le,Moment.before] at * <;> omega
  refine ⟨v,good,fun y => ?_⟩
  rw [mem_creationCandidates]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,fun j _ => ?_⟩
    have a := h i u
    have b := (ClaimTransfer.Future.laterBounds (lo j) (hi i)).2
    apply trans (b := hi i) _ b
    change le (ClaimTransfer.Future.later (lo y) (hi i)) _
    unfold ClaimTransfer.Future.later
    split <;> simp [le,Moment.before] at a ⊢ <;> omega
  rintro ⟨n,h⟩
  exact ⟨n,fun j p => trans (good y n).1 (trans (h j p) (good j p).2)⟩

theorem exact (x : I) (ok : ∀ i ∈ xs, le (lo i) (hi i)) :
    x ∈ creationCandidates xs lo hi ↔ ∃ v, valid xs lo hi v ∧ first xs v x := by
  constructor
  · intro h
    obtain ⟨v,g,p⟩ := common xs lo hi x ((mem_creationCandidates ..).mp h).1 ok
    exact ⟨v,g,(p x).mp h⟩
  rintro ⟨v,g,n,h⟩
  exact (mem_creationCandidates ..).mpr
    ⟨n,fun j p => trans (g x n).1 (trans (h j p) (g j p).2)⟩

end Obligations.Audit.BookEarliest
