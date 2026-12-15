import Audit.BookImputeGroup
namespace Obligations.Audit.BookImpute
open PaymentAllocation Consistency Composition

abbrev Tiers := List (List Nat)
def funded : Tiers → Nat → Tiers → Prop
  | [], _, [] => True
  | g::gs, paid, r::rs => scaled (total g) (min paid (total g)) g r ∧ funded gs (paid-total g) rs
  | _, _, _ => False

def integral : Tiers → Nat → Prop
  | [], _ => True
  | g::gs, paid => fits (total g) (min paid (total g)) g ∧ integral gs (paid-total g)

def credit : Tiers → Nat → Tiers
  | [], _ => []
  | g::gs, paid => divide (total g) (min paid (total g)) g :: credit gs (paid-total g)

def sum : Tiers → Nat
  | [] => 0
  | g::gs => total g + sum gs

theorem solve (gs : Tiers) (paid : Nat) (rs : Tiers) :
    funded gs paid rs ↔ integral gs paid ∧ rs = credit gs paid := by
  induction gs generalizing paid rs with
  | nil => cases rs <;> simp [funded,integral,credit]
  | cons g gs ih =>
    cases rs with
    | nil => simp [funded,credit]
    | cons r rs =>
      rw [funded,exact_shares _ _ _ _ (Nat.min_le_right ..) (Nat.le_refl _),ih,credit,integral]
      simp [and_assoc,and_left_comm,and_comm]

theorem whole (gs : Tiers) (paid : Nat) (rs : Tiers) (h : funded gs paid rs) :
    sum rs = min paid (sum gs) := by
  induction gs generalizing paid rs with
  | nil => cases rs <;> simp_all [sum,funded]
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      rw [sum,sum,conservation _ _ _ h.1,ih _ _ h.2]
      omega

def permitted : Tiers → Nat → Bool
  | [], _ => true
  | g::gs, paid =>
    g.all (fun n => decide (total g ∣ min paid (total g)*n)) && permitted gs (paid-total g)

def execute (gs : Tiers) (paid : Nat) : Option Tiers :=
  if permitted gs paid then some (credit gs paid) else none

theorem run (gs : Tiers) (paid : Nat) (rs : Tiers) :
    execute gs paid = some rs ↔ funded gs paid rs := by
  have check : permitted gs paid = true ↔ integral gs paid := by
    induction gs generalizing paid with
    | nil => simp [permitted,integral]
    | cons g gs ih => simp [permitted,integral,fits,List.all_eq_true,ih]
  rw [solve,execute]
  rw [← check]
  split
  · rename_i h; simp [h]; exact eq_comm
  rename_i h; simp [h]

theorem gap (gs : Tiers) (paid : Nat) :
    execute gs paid = none ↔ ¬ ∃ rs, funded gs paid rs := by
  simp only [← run]
  cases execute gs paid <;> simp

end Obligations.Audit.BookImpute
