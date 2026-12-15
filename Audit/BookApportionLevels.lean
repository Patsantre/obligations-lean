import Audit.BookPriorExample
namespace Obligations.Audit.BookApportion
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity

abbrev Amounts := String → Nat
abbrev Matrix := String → Amounts

def sum (v : Amounts) : List String → Nat
  | [] => 0
  | k::ks => v k + sum v ks

def distinct : List String → Prop
  | [] => True
  | k::ks => k ∉ ks ∧ distinct ks

def uniqueNames : List String → Bool
  | [] => true
  | k::ks => decide (k ∉ ks) && uniqueNames ks

theorem names (ks : List String) : uniqueNames ks = true ↔ distinct ks := by
  induction ks <;> simp_all [uniqueNames,distinct]

def level (c : Amounts) (t : Nat) : List String → Amounts
  | [] => fun _ => 0
  | k::ks => fun j => if j = k then min t (c k) else level c (t-c k) ks j

theorem limited (c : Amounts) (ks : List String) (j : String) (t : Nat) :
    level c t ks j ≤ c j := by
  induction ks generalizing t with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    rw [level]
    dsimp only
    split
    · subst j; omega
    exact ih _

theorem growing (c : Amounts) (ks : List String) (j : String) (t u : Nat) (le : t ≤ u) :
    level c t ks j ≤ level c u ks j := by
  induction ks generalizing t u with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [level,level]
    dsimp only
    split
    · omega
    exact ih _ _ (by omega)

theorem zero (c : Amounts) (ks : List String) (j : String) : level c 0 ks j = 0 := by
  induction ks <;> simp_all [level]

theorem same (ks : List String) (v w : Amounts) (h : ∀ j ∈ ks, v j = w j) :
    sum v ks = sum w ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [sum,sum,h _ (.head _),ih (fun j m => h j (.tail _ m))]

theorem filled (c : Amounts) (ks : List String) (h : distinct ks) (t : Nat) :
    sum (level c t ks) ks = min t (sum c ks) := by
  induction ks generalizing t with
  | nil => simp [sum]
  | cons k ks ih =>
    rw [sum,sum,same ks _ (level c (t-c k) ks) (by
      intro j m
      have ne : j ≠ k := by rintro rfl; exact h.1 m
      simp [level,ne]),ih h.2]
    simp only [level,if_true]
    omega

theorem delta (ks : List String) (v w : Amounts) (le : ∀ j ∈ ks, v j ≤ w j) :
    sum v ks + sum (fun j => w j - v j) ks = sum w ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := ih (fun j m => le _ (.tail _ m))
    have b := le k (.head _)
    simp only [sum]
    omega

end Obligations.Audit.BookApportion
