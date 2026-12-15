import Audit.BookOrderForced
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

def collision (n : Nat) (_ : Unit) : Observation Nat :=
  ⟨[⟨1,⟨4,0⟩,300⟩,⟨2,⟨5,0⟩,450⟩,⟨3,⟨5,0⟩,450⟩,⟨4,⟨6,0⟩,200⟩],⟨5,0⟩,Lot.id,n⟩

example : status (collision 300) [()] 2 = .after ∧
    status (collision 750) [()] 2 = .both ∧
    status (collision 750) [()] 3 = .both ∧
    status (collision 1200) [()] 2 = .before ∧
    status (collision 751) [()] 2 = .conflict ∧
    status (collision 750) [()] 1 = .unrelated ∧
    status (collision 750) [()] 4 = .unrelated := by decide

def pair (n : Nat) : Bool → Observation Nat
  | false => collision 750 ()
  | true => ⟨[⟨2,⟨5,0⟩,450⟩],⟨5,0⟩,Lot.id,n⟩

example : status (pair 450) [true,false,true] 3 = .after ∧
    status (pair 0) [false,true] 3 = .before := by decide

def clash (i : Bool) : Observation Nat :=
  ⟨[⟨2,⟨5,0⟩,450⟩],⟨5,0⟩,Lot.id,if i then 450 else 0⟩

example : passes clash [false] = true ∧ passes clash [true] = true ∧
    passes clash [false,true] = false := by decide

theorem impossible : ¬∃ f, ∀ i, accepts (clash i) f :=
  mt (finite_orders clash [false,true] (by intro i; cases i <;> simp)).mpr (by decide)

example : passes (collision 751) [] = true := by rfl
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
