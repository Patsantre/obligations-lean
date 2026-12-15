import Audit.BookJointAmountsField
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}

variable (key : J → X) (vs : X → List Nat) (r : J → Nat → List (Content E))

theorem many :
    (∃ n : X → Nat, ∃ z : E → Prop, ∀ j, n (key j) ∈ vs (key j) ∧
      covers z (r j (n (key j)))) ↔
    ∀ js : List J, ∃ n : X → Nat, ∃ z : E → Prop, ∀ j ∈ js, n (key j) ∈ vs (key j) ∧
      covers z (r j (n (key j))) := by
  constructor
  · rintro ⟨n,z,h⟩ js
    exact ⟨n,z,fun j _ => h j⟩
  intro all
  letI : DecidableEq X := Classical.typeDecidableEq X
  let test := fun j => requirement (key j) (vs (key j)) (r j)
  have small : FiniteCharacter.finiteCases test := by
    intro js
    obtain ⟨n,z,h⟩ := all js
    exact ⟨pack n z,h⟩
  obtain ⟨s,h⟩ := (FiniteCharacter.compact test (fun _ => fieldTests ..)).mpr small
  exact ⟨amt s,seen s,h⟩

def down : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1)::down n

theorem down_exact (n v : Nat) : v ∈ down n ↔ v ≤ n := by
  induction n with
  | zero => simp [down]
  | succ n ih =>
    rw [down,List.mem_cons,ih]
    omega

open SuretyConsistency (FilingBounds)

def values (x : FilingBounds) :=
  (down (min x.collectible (x.upper+x.concurrent))).filter
    (fun v => decide (min x.collectible x.lower ≤ v))

theorem values_exact (x : FilingBounds) (v : Nat) :
    v ∈ values x ↔ min x.collectible x.lower ≤ v ∧
      v ≤ min x.collectible (x.upper+x.concurrent) := by
  simp [values,List.mem_filter,down_exact,and_comm]

end Obligations.Audit.BookJointAmounts
