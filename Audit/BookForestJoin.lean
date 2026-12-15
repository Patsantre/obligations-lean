import Audit.BookForestSelect
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {Q K : Type} {V : K → Type}
variable (f : Forest Q) (P : Q → (∀ k, V k) → Prop) (uses : Q → K → Prop)
local notation "O" => Outcome K V

inductive Path (k : K) : Q → Q → Prop where
  | refl (i : Q) : Path k i i
  | link (i : Q) : uses (f.parent i) k → uses i k → Path k (f.parent i) i
  | rev {i j} : Path k i j → Path k j i
  | chain {i j l} : Path k i j → Path k j l → Path k i l

def connected := ∀ k i j, uses i k → uses j k → Path f uses k i j
def localRule := ∀ i x y, P i x → (∀ k, uses i k → x k = y k) → P i y

theorem join (paths : connected f uses) (depends : localRule P uses)
    (ne : present P) (edge : supports f P uses) (base : O) :
    ∃ w, ∀ i, P i w := by
  letI := Classical.propDecidable
  let x := fun i => choose f P uses ne edge (f.level i) i
  have same (k : K) (i j : Q) (p : Path f uses k i j) : x i k = x j k := by
    induction p with
    | refl => rfl
    | link i h g => exact adjacent f P uses ne edge i k h g
    | rev _ ih => exact ih.symm
    | chain _ _ h g => exact h.trans g
  let w := fun k => if h : ∃ i, uses i k then x h.choose k else base k
  refine ⟨w,fun i => depends i (x i) w (admitted f P uses ne edge _ i) ?_⟩
  intro k m
  have here : ∃ j, uses j k := ⟨i,m⟩
  simp only [w,dif_pos here]
  exact same k i here.choose (paths k i here.choose m here.choose_spec)

end Obligations.Audit.BookForest
