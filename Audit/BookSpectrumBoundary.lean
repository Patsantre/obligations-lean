import Audit.BookSpectrumThin
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I K : Type} {V : K → Type}

def single (i : Nat) : Report Nat (fun _ => Bool) :=
  fun k => if k = i then some true else none

theorem unseen (xs : List Nat) : ∃ i, i ∉ xs := by
  suffices h : ∃ n, ∀ i ∈ xs, i < n by
    obtain ⟨n,a⟩ := h
    exact ⟨n,fun m => Nat.lt_irrefl _ (a _ m)⟩
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,f⟩ := ih
    refine ⟨x+n+1,?_⟩
    intro i m
    cases m with
    | head => omega
    | tail _ t => have := f i t; omega

theorem no_uniform_list (xs : List Nat) :
    ∃ ks o, part ks (fun i => [single i]) xs o ∧ ¬whole ks (fun i => [single i]) o := by
  obtain ⟨i,h⟩ := unseen xs
  let o := fun j => decide (j ≠ i)
  refine ⟨[i],o,⟨o,fun _ _ => rfl,?_⟩,?_⟩
  · intro j m
    have ne : j ≠ i := by intro e; subst j; exact h m
    refine ⟨single j,.head _,?_⟩
    intro k v e
    by_cases a : k = j
    · subst k; simpa [single,o,ne] using e
    simp [single,a] at e
  rintro ⟨w,a,g⟩
  obtain ⟨f,m,b⟩ := g i
  simp at m
  subst f
  have t := (a i (.head _)).symm.trans (b i true (by simp [single]))
  simp [o] at t

end Obligations.Audit.BookSpectrum
