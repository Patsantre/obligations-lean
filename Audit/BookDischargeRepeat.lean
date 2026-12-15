import Audit.BookDischargeConditions
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def original (p : Nat) : Conditions := ⟨p,0,.openTerm none⟩
def raise (p cap : Nat) : Amendment where
  effectiveOn := 0
  revised := original p
  advance := some {maxPrincipal := some cap}

def amend (prior cap next : Nat) :=
  (reading (original prior) (some (raise next cap)) 0 0).surety.principal

theorem single (prior cap next : Nat) :
    amend prior cap next = if next ≤ max prior cap then next else prior := by
  simp [amend,reading,original,raise,Bounds.includes,Option.any]
  split <;> split <;> first | rfl | omega

def series (prior cap : Nat) : List Nat → Nat
  | [] => prior
  | n :: ns => series (amend prior cap n) cap ns

theorem never_exceeds (prior cap : Nat) (ns : List Nat) :
    series prior cap ns ≤ max prior cap := by
  induction ns generalizing prior with
  | nil => exact Nat.le_max_left _ _
  | cons n ns ih =>
    rw [series]
    have h := ih (amend prior cap n)
    exact Nat.le_trans h (by rw [single]; split <;> omega)

theorem unapproved (originalAmount limit x y : Nat)
    (h : max originalAmount limit < y) (decrease : y ≤ x) :
    series originalAmount limit [x,y] = originalAmount ∧
    amend x limit y = y ∧ originalAmount < y := by
  simp only [series,single]
  repeat' split
  all_goals omega

end Obligations.Audit.BookDischarge
