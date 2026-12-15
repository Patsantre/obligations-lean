import Audit.BookForestCheck
namespace Obligations.Audit.BookForest
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000


def children : Nat → List Nat
  | 0 => [1]
  | 1 => [2]
  | _ => []
def exampleScope (i : Nat) (_ : Unit) := i ≠ 1
def rows (i : Nat) : List (Unit → Bool) := [fun _ => i == 2]
def cmp (i j : Nat) (x y : Unit → Bool) :=
  if i == 1 || j == 1 then true else x () == y ()

theorem broken :
    accepted (V := fun _ : Unit => Bool) rows children cmp [0] 2 = true ∧
    ¬ ∃ w, ∀ i, table (V := fun _ : Unit => Bool) exampleScope rows i w := by
  refine ⟨by decide,?_⟩
  rintro ⟨w,h⟩
  obtain ⟨x,m,hx⟩ := h 0
  obtain ⟨y,n,hy⟩ := h 2
  simp [rows] at m n
  subst x y
  have a : w () = false := hx () (by unfold exampleScope;decide) (by unfold exampleScope;decide)
  have b : w () = true := hy () (by unfold exampleScope;decide) (by unfold exampleScope;decide)
  exact Bool.noConfusion (a.symm.trans b)

def repaired (i : Nat) : List (Unit → Bool) :=
  if i == 1 then [fun _ => false,fun _ => true] else rows i
def equalAt (_ _ : Nat) (x y : Unit → Bool) := x () == y ()

theorem delayed :
    accepted (V := fun _ : Unit => Bool) repaired children equalAt [0] 1 = true ∧
    accepted (V := fun _ : Unit => Bool) repaired children equalAt [0] 2 = false := by decide


end Obligations.Audit.BookForest
