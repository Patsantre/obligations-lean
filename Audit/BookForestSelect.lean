import Audit.BookOptionCoverIntake
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {Q K : Type} {V : K → Type}
structure Forest (Q : Type) where
  parent : Q → Q
  level : Q → Nat
  down : ∀ i, parent i ≠ i → level (parent i) < level i

variable (f : Forest Q) (P : Q → (∀ k, V k) → Prop) (uses : Q → K → Prop)
local notation "O" => Outcome K V

def agrees (i j : Q) (x y : O) := ∀ k, uses i k → uses j k → x k = y k

def supports := ∀ i, f.parent i ≠ i → ∀ x, P (f.parent i) x →
  ∃ y, P i y ∧ agrees (V := V) uses (f.parent i) i x y

def present := ∀ i, ∃ y, P i y


noncomputable def choose (nonempty : present P) (step : supports f P uses) :
    Nat → (Q → (O))
  | 0 => fun i => (nonempty i).choose
  | n+1 => fun i => by
    letI := Classical.propDecidable
    let x := choose nonempty step n (f.parent i)
    exact if h : f.parent i ≠ i ∧ P (f.parent i) x then (step i h.1 x h.2).choose
      else (nonempty i).choose

variable (ne : present P) (edge : supports f P uses)
local notation "Pick" => choose f P uses ne edge

theorem admitted (n : Nat) (i : Q) : P i (Pick n i) := by
  cases n with
  | zero => exact (ne i).choose_spec
  | succ n =>
    rw [choose]
    dsimp only
    split
    · rename_i h
      exact (edge i h.1 _ h.2).choose_spec.1
    exact (ne i).choose_spec

theorem settled (i : Q) (n : Nat) (le : f.level i ≤ n) : Pick (n+1) i = Pick n i := by
  induction n generalizing i with
  | zero =>
    have e : f.parent i = i := Classical.byContradiction fun h => by
      have := f.down i h
      omega
    simp [choose,e]
  | succ n ih =>
    by_cases e : f.parent i = i
    · simp [choose,e]
    have lt := f.down i e
    have eq := ih (f.parent i) (by omega)
    letI := Classical.propDecidable
    exact congrArg (fun x => if h : f.parent i ≠ i ∧ P (f.parent i) x then
      (edge i h.1 x h.2).choose else (ne i).choose) eq

theorem after (i : Q) (n : Nat) (le : f.level i ≤ n) : Pick n i = Pick (f.level i) i := by
  induction n with
  | zero => rw [show f.level i = 0 by omega]
  | succ n ih =>
    by_cases e : f.level i = n+1
    · rw [e]
    rw [settled f P uses ne edge i n (by omega),ih (by omega)]

theorem adjacent (i : Q) :
    agrees (V := V) uses (f.parent i) i (Pick (f.level (f.parent i)) (f.parent i)) (Pick (f.level i) i) := by
  by_cases e : f.parent i = i
  · rw [e];exact fun _ _ _ => rfl
  have lt := f.down i e
  rw [←after f P uses ne edge (f.parent i) (f.level i) (by omega)]
  let x := Pick (f.level i) (f.parent i)
  have ok := admitted f P uses ne edge (f.level i) (f.parent i)
  have eq : Pick (f.level i+1) i = (edge i e x ok).choose := by
    rw [choose]
    dsimp only
    rw [dif_pos ⟨e,ok⟩]
  rw [←settled f P uses ne edge i (f.level i) (Nat.le_refl _),eq]
  exact (edge i e x ok).choose_spec.2

end Obligations.Audit.BookForest
