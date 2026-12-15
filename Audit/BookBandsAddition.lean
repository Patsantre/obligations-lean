import Audit.BookBandsDirect
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
local notation "P" => protection t key tr part u w day

def upper (p : Protected) := p.confirmed + p.undecided

theorem union_bound {A B C : Nat → Prop} (n : Nat) (h : ∀ i, C i → A i ∨ B i) :
    count C n ≤ count A n + count B n := by
  have within : count C n ≤ count (fun i => A i ∨ (B i ∧ ¬ A i)) n := by
    refine mono_count _ ?_
    intro j _ c
    by_cases a : A j
    · exact Or.inl a
    exact Or.inr ⟨(h j c).resolve_left a,a⟩
  rw [disjoint_count _ (fun j _ a b => b.2 a)] at within
  exact Nat.le_trans within (Nat.add_le_add_left (mono_count _ fun j _ b => b.1) _)

theorem spread (f : Submission Id Party) (active : m.day ≤ day)
    (h : ∀ a ∈ f::xs, direct a) :
    upper (protection t key tr part u w day (f::xs) (some m)) ≤ upper (protection t key tr part u w day [f] (some m)) + upper (protection t key tr part u w day xs (some m)) := by
  simp only [upper,upper_count]
  apply union_bound
  intro j hj
  obtain ⟨a,mem,protectedA⟩ := (direct_exact _ _ _ _ _ _ _ _ _ _ _ active h).mp hj
  rcases List.mem_cons.mp mem with rfl|e
  · exact Or.inl protectedA
  exact Or.inr ((direct_exact _ _ _ _ _ _ _ _ _ _ _ active
    (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))).mpr ⟨a,e,protectedA⟩)

theorem no_actions (active : m.day ≤ day) : upper (protection t key tr part u w day [] (some m)) = 0 := by
  rw [upper,upper_count]
  have no (j : Nat) (_ : j < u.past) : U [] u false j ↔ False := by
    rw [decomposition _ _ _ _ _ _ _ _ _ _ _ active]
    simp
  rw [congr_count _ no,empty_count]

end Obligations.Audit.BookBands
