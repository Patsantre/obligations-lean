import Audit.BookCoherenceChain
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

variable (group : History → T) (scope : History → Prop)

theorem stable (enough : ∀ b, scope b → credited c ≤ high (vary c b))
    (same : ∀ b, scope b → ∀ d, scope d → group b = group d →
      low (vary c b) = low (vary c d)) :
    uniform (refs c) (moving c) (marks group) r scope := by
  apply (choices ..).mpr
  refine ⟨fun b => max (low (vary c b)) (credited c),?_,?_⟩
  · intro b hb
    exact ⟨Nat.le_refl _,Nat.max_le.mpr ⟨ordered _,enough b hb⟩⟩
  rintro b hb d hd (eq|eq)
  · dsimp only
    rw [same b hb d hd eq]
  simp only [low,vary,eq]

theorem local_iff :
    works (refs c) (moving c) scope r ↔ ∀ b, scope b → credited c ≤ high (vary c b) := by
  constructor
  · rintro ⟨_,h⟩ b hb
    have test := (IdentityCompact.whole (refs c) (db c) (assess b r) (domain scope r)).mp
      (h _ ⟨hb,rfl⟩)
    obtain ⟨o,w⟩ := (IdentityCompact.realizes_iff _ _ _ (legal c r b) _).mp test
    have range := (read c r b o (fun i => w i trivial)).1
    exact Nat.le_trans (Nat.max_le.mp range.1).2 range.2
  intro enough
  exact pointwise _ _ _ _ _ (stable c r id scope enough (by rintro b _ d _ e; cases e; rfl))

theorem fresh :
    uniform (refs c) (moving c) (marks id) r scope ↔ works (refs c) (moving c) scope r := by
  refine ⟨pointwise _ _ _ _ _,fun h => stable c r id scope ((local_iff ..).mp h) ?_⟩
  rintro b _ d _ e
  change b = d at e
  rw [e]

end Obligations.Audit.BookCoherence.Filings
