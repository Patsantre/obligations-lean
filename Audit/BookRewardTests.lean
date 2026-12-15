import Audit.BookRewardClaim
namespace Obligations.Audit.BookReward
open Formation
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type}

def time (n : Nat) : Moment := ⟨1,n⟩
def evidence : Nat → Evidence
  | 0 => .pending
  | 1 => .decided false (time 2)
  | _ => .decided true (time 2)

def trial (k : Kind) (a b cut seen x y z : Nat) (xs : List Nat) :=
  let f : File Nat := ⟨"lost",0,10,time a,time b,evidence x,
    fun c => evidence (if c = 1 then y else z)⟩
  [0,1,2].filter (select f k (time cut) (time seen) xs)

theorem unresolved : trial .reward 1 2 2 2 2 2 0 [1,2] = [] := by decide
theorem duplicate : trial .expenses 1 2 2 2 2 2 1 [0,1,1,2] = [1] := by decide
theorem later : trial .reward 0 1 1 1 2 2 1 [1,2] = [] ∧
    trial .reward 0 1 1 2 2 2 1 [1,2] = [1] := by decide

end Obligations.Audit.BookReward
