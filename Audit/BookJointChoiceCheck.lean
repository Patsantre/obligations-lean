import Audit.BookJointChoiceCore
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ChoiceOfPerformance
def series (h : Holder) (cut first second x y : Nat) :=
  file h cut [notice h first x, notice .creditor second y]

def input (h : Holder) (cut first second x y mask : Nat) : Nat → List (Content Action)
  | 0 => (series h cut first second x y).row
  | 1 => if mask % 2 = 1 then left else [silenceAt 7]
  | 2 => if mask / 2 % 2 = 1 then right else [silenceAt 8]
  | _ => if mask / 4 = 1 then left else [warningAt 9]

def trial (h : Holder) (cut first second x y mask : Nat) : List Nat :=
  match diagnose (input h cut first second x y mask) [0,1,2,3] with
  | .inl xs => 0 :: [7,8,9].filter (fun i => xs.contains (warningAt i))
  | .inr js => 1 :: js

theorem irreducible :
    trial .debtor 4 5 5 7 8 3 = [1,2,1,0] ∧
    trial .debtor 5 5 5 7 8 3 = [1,2,0] ∧
    trial .debtor 5 4 5 7 8 2 = [0,8,9] := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookJointChoice
