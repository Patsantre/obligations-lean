import Audit.BookCoherenceLinks
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

variable (group : History → T) (scope : History → Prop)

inductive Chain : History → History → Prop
  | edge {b d} : scope b → scope d → linked group b d → Chain b d
  | reverse {b d} : Chain b d → Chain d b
  | trans {b d z} : Chain b d → Chain d z → Chain b z

def compatible :=
  ∀ b, scope b → ∀ d, scope d → Chain group scope b d →
    max (low (vary c b)) (credited c) ≤ high (vary c d)

theorem constant {f} (s : selection c group scope f) {b d}
    (path : Chain group scope b d) : f b = f d := by
  induction path with
  | edge hb hd link => exact s.2 _ hb _ hd link
  | reverse _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def cap (b : History) (n : Nat) :=
  ∃ d, scope d ∧ Chain group scope b d ∧ high (vary c d) = n

theorem lowest (b : History) (hb : scope b) :
    ∃ n, cap c group scope b n ∧ ∀ m, cap c group scope b m → n ≤ m := by
  have one : ∃ n, cap c group scope b n := ⟨_,b,hb,.edge hb hb (.inl rfl),rfl⟩
  obtain ⟨n,h,le⟩ := (BookPropagation.minimum Unit).least () _ one
  exact ⟨n,h,fun m hm => Nat.le_trans (Nat.le_of_eq ((le m hm).1.symm)) (Nat.min_le_right ..)⟩

theorem chain_iff : uniform (refs c) (moving c) (marks group) r scope ↔
    compatible c group scope := by
  rw [choices]
  constructor
  · rintro ⟨f,s⟩ b hb d hd path
    exact Nat.le_trans (s.1 b hb).1 (Nat.le_trans
      (Nat.le_of_eq (constant c group scope s path)) (s.1 d hd).2)
  intro h
  letI := Classical.propDecidable
  let f := fun b => if hb : scope b then (lowest c group scope b hb).choose else 0
  have small (b) (hb : scope b) :
      cap c group scope b (f b) ∧ ∀ m, cap c group scope b m → f b ≤ m := by
    simp only [f,dif_pos hb]
    exact (lowest c group scope b hb).choose_spec
  have step (b d) (hb : scope b) (hd : scope d) (path : Chain group scope b d) :
      f b ≤ f d := by
    obtain ⟨z,hz,via,e⟩ := (small d hd).1
    exact (small b hb).2 _ ⟨z,hz,.trans path via,e⟩
  refine ⟨f,?_,?_⟩
  · intro b hb
    obtain ⟨d,hd,path,e⟩ := (small b hb).1
    exact ⟨Nat.le_trans (h b hb d hd path) (Nat.le_of_eq e),
      (small b hb).2 _ ⟨b,hb,.edge hb hb (.inl rfl),rfl⟩⟩
  intro b hb d hd link
  have path : Chain group scope b d := .edge hb hd link
  exact Nat.le_antisymm (step b d hb hd path) (step d b hd hb (.reverse path))

end Obligations.Audit.BookCoherence.Filings
