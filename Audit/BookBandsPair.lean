import Audit.BookBandsAmount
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

theorem decomposition (active : m.day ≤ day) :
    U xs u certain i ↔ inside u i ∧ ∃ f ∈ xs, S false certain i f ∧
      (day ≤ w.last ∨ ∃ g ∈ xs, S true certain i g) := by
  simp only [protectedUnit,present,Option.any,decide_eq_true active,ne_eq,not_true_eq_false,false_or]
  constructor
  · rintro ⟨hu,a,f,mem,ok⟩
    exact ⟨hu,f,mem,ok,a⟩
  rintro ⟨hu,f,mem,ok,a⟩
  exact ⟨hu,a,f,mem,ok⟩

theorem at_most_two (active : m.day ≤ day) :
    U xs u certain i ↔ ∃ f ∈ xs, ∃ g ∈ xs, U [f,g] u certain i := by
  rw [decomposition _ _ _ _ _ _ _ _ _ _ _ active]
  constructor
  · rintro ⟨hu,f,hf,a,h⟩
    rcases h with live|⟨g,hg,b⟩
    · exact ⟨f,hf,f,hf,(decomposition _ _ _ _ _ _ _ _ _ _ _ active).mpr
        ⟨hu,f,by simp,a,Or.inl live⟩⟩
    exact ⟨f,hf,g,hg,(decomposition _ _ _ _ _ _ _ _ _ _ _ active).mpr
      ⟨hu,f,by simp,a,Or.inr ⟨g,by simp,b⟩⟩⟩
  rintro ⟨f,hf,g,hg,p⟩
  have sub (x) (mem : x ∈ [f,g]) : x ∈ xs := by
    simp at mem
    rcases mem with rfl|rfl <;> assumption
  obtain ⟨hu,x,hx,a,h⟩ := (decomposition _ _ _ _ _ _ _ _ _ _ _ active).mp p
  refine ⟨hu,x,sub x hx,a,h.imp id ?_⟩
  rintro ⟨y,hy,b⟩
  exact ⟨y,sub y hy,b⟩

end Obligations.Audit.BookBands
