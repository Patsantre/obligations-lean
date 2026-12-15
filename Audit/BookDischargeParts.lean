import Audit.BookDischargeSuccession
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def total : List Nat → Nat
  | [] => 0
  | n :: ns => n + total ns

def reduce (p : PrincipalParts) (order : Imputation) : List Nat → PrincipalParts
  | [] => p
  | x :: xs => reduce (p.apply x order).remaining order xs

theorem merge (p : PrincipalParts) (x y : Nat) (order : Imputation) :
    ((p.apply x order).remaining.apply y order).remaining =
      (p.apply (x+y) order).remaining := by
  cases order <;> simp only [PrincipalParts.apply,PrincipalParts.mk.injEq] <;> omega

theorem history (p : PrincipalParts) (ns : List Nat) (order : Imputation) :
    reduce p order ns = (p.apply (total ns) order).remaining := by
  induction ns generalizing p with
  | nil => cases order <;> cases p <;> simp [reduce,total,PrincipalParts.apply]
  | cons n ns ih => rw [reduce,total,ih,merge]

theorem differs (p : PrincipalParts) (ns : List Nat) :
    (reduce p .securedFirstByAgreement ns).secured < (reduce p .unsecuredFirst ns).secured ↔
      0 < p.secured ∧ 0 < p.unsecured ∧ 0 < total ns ∧ total ns < p.secured+p.unsecured := by
  rw [history,history,uncoveredIsPaidFirst]
  simp only [PrincipalParts.apply]
  omega

theorem liquidation (p : PrincipalParts) (ns : List Nat) (filed : Nat) :
    min (reduce p .unsecuredFirst ns).secured filed =
      min filed (min p.secured (p.secured+p.unsecured-total ns)) := by
  rw [history,uncoveredIsPaidFirst,Nat.min_comm]

end Obligations.Audit.BookDischarge
