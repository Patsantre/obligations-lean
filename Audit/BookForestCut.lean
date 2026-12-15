import Audit.BookForestPrune
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {Q K : Type} {V : K → Type}
variable (f : Forest Q) (P : Q → (∀ k, V k) → Prop) (uses : Q → K → Prop)
local notation "O" => Outcome K V

variable (d : Nat)
def frontier (i : Q) (x : O) := f.level i ≤ d → rest f P uses d i x
local notation "Part" => frontier f P uses d

theorem branches : supports f (Part) uses := by
  intro i ne x h
  by_cases hi : f.level i ≤ d
  · have lt := f.down i ne
    have step := earlier f P uses (f.parent i) x _ (d - f.level i + 1)
      (by omega : d - f.level i + 1 ≤ d - f.level (f.parent i)) (h (by omega))
    obtain ⟨y,a,g⟩ := step.2 i rfl (Ne.symm ne)
    exact ⟨y,fun _ => a,g⟩
  exact ⟨x,fun e => (hi e).elim,fun _ _ _ => rfl⟩

def roots := ∀ i, f.parent i = i → ∃ x, keep f P uses d i x

theorem nonempty (top : roots f P uses d) : present (Part) := by
  suffices ∀ n i, f.level i ≤ n → ∃ x, Part i x from fun i => this _ i (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i hi
    have e : f.parent i = i := Classical.byContradiction fun ne => by
      have := f.down i ne
      omega
    obtain ⟨x,h⟩ := top i e
    exact ⟨x,fun _ => earlier f P uses i x d _ (Nat.sub_le ..) h⟩
  | succ n ih =>
    intro i hi
    by_cases eq : f.parent i = i
    · obtain ⟨x,h⟩ := top i eq
      exact ⟨x,fun _ => earlier f P uses i x d _ (Nat.sub_le ..) h⟩
    have lt := f.down i eq
    obtain ⟨x,h⟩ := ih (f.parent i) (by omega)
    obtain ⟨y,g,_⟩ := branches f P uses d i eq x h
    exact ⟨y,g⟩

theorem assemble (paths : connected f uses) (loc : localRule P uses) (base : O)
    (top : roots f P uses d) : ∃ w, ∀ i, f.level i ≤ d → P i w := by
  have dep : localRule (Part) uses := by
    intro i x y h eq hi
    exact localKeep f P uses loc _ i x y (h hi) eq
  obtain ⟨w,h⟩ := join f (Part) uses paths dep (nonempty f P uses d top) (branches f P uses d) base
  exact ⟨w,fun i hi => original f P uses _ i w (h i hi)⟩

end Obligations.Audit.BookForest
