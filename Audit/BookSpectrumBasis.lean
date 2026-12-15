import Audit.BookSpectrumFields
namespace Obligations.Audit.BookSpectrum
open Consistency Composition ParagraphFields BookProjection
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {I K : Type} {V : K → Type}

variable (ks : List K) (rows : I → List (Report K V))

def enough (base : Outcome K V) (free : List K) (xs : List I) :=
  ∀ o, region ks free base o → (∀ i ∈ xs, permits ks (rows i) o) → ∀ i, permits ks (rows i) o

theorem descend (n : Nat) (free : List K) (len : free.length = n) (base : Outcome K V) :
    ∃ xs, enough ks rows base free xs := by
  induction n using Nat.strongInductionOn generalizing free base with
  | ind n ih =>
    by_cases ex : ∃ u, region ks free base u ∧ ∃ i, ¬permits ks (rows i) u
    · obtain ⟨u,a,i,h⟩ := ex
      let handles (f : Report K V) (ys : List I) := ∀ o, region ks free base o →
        matchesOn ks o f → (∀ j ∈ ys, permits ks (rows j) o) → ∀ j, permits ks (rows j) o
      obtain ⟨sets,_,select⟩ := BookBasis.chooseTests (rows i) handles
      refine ⟨i :: sets.bind id,?_⟩
      intro o g pass
      obtain ⟨f,b,p⟩ := pass i (.head _)
      obtain ⟨us,l,t⟩ := shrink ks free base u a f (fun m => h ⟨f,b,m⟩) o g p
      obtain ⟨ys,s⟩ := ih us.length (by omega) us rfl o
      obtain ⟨zs,m,c⟩ := select f b ⟨ys,fun w r hit => s _ (t w r hit)⟩
      exact c o g p (fun j v => pass j (.tail _ (BookJointChoice.bind_mem.mpr ⟨zs,m,v⟩)))
    refine ⟨[],?_⟩
    intro o a _ i
    exact Classical.byContradiction fun no => ex ⟨o,a,i,no⟩

theorem finite_basis :
    ∃ xs : List I, ∀ o, (∀ i, permits ks (rows i) o) ↔ ∀ i ∈ xs, permits ks (rows i) o := by
  by_cases h : Nonempty (Outcome K V)
  · obtain ⟨base⟩ := h
    obtain ⟨xs,s⟩ := descend ks rows ks.length ks rfl base
    exact ⟨xs,fun o => ⟨fun f i _ => f i,s o (fun _ a b => False.elim (b a))⟩⟩
  exact ⟨[],fun o => False.elim (h ⟨o⟩)⟩

end Obligations.Audit.BookSpectrum
