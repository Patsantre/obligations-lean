import Audit.BookPropagationDecision
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}

private theorem smallest (p : Nat → Prop) (n : Nat) (ok : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases earlier : ∃ j, p j ∧ j < n
    · obtain ⟨j,h,lt⟩ := earlier
      exact ih j lt h
    exact ⟨n,ok,fun j h => Nat.le_of_not_gt (fun lt => earlier ⟨j,h,lt⟩)⟩


def minimum (K : Type) : Preference K (fun _ => Nat) where
  op _ := min
  select := by intro _ u v; change min u v = u ∨ min u v = v; omega
  least := by
    rintro k p ⟨n,h⟩
    obtain ⟨x,hx,low⟩ := smallest p n h
    exact ⟨x,hx,fun y hy => ⟨Nat.min_eq_left (low y hy),Nat.min_eq_right (low y hy)⟩⟩

namespace Tests
def line (u v : Nat) : Report Bool (fun _ => Nat) := fun i => some (if i then u else v)
def cycle (flip : Bool) : Bool → List (Report Bool (fun _ => Nat))
  | false => [line 0 0,line 1 1]
  | true => if flip then [line 0 1,line 1 0] else [line 0 0,line 1 1]

def both := [false,true]

theorem cycle_test :
    scan both both (cycle true) = true ∧
    pairTest both both (cycle true) (minimum Bool).op = false ∧
    decideRows both both (cycle true) (minimum Bool).op = false ∧
    decideRows both both (cycle false) (minimum Bool).op = true := by decide

theorem cycle_exact (flip : Bool) :
    (∃ o, ∀ i, fits (cycle flip) i o) ↔ flip = false := by
  have full : ∀ i, i ∈ both := by intro i; cases i <;> simp [both]
  rw [← decide_exact both both _ full full (minimum Bool) (fun _ => 0)]
  cases flip <;> decide

end Tests
end Obligations.Audit.BookPropagation
