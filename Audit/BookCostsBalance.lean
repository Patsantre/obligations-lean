import Audit.BookBridgeTests
import Obligations.ClaimTransferExamples
namespace Obligations.Audit.BookCosts
open ClaimTransfer PluralObligation

theorem balance (b : CostBalance) :
    b.solidary.remaining = b.necessaryIncrease - (b.fromOld+b.fromNew) ∧
    b.solidary.received + b.excess = b.fromOld+b.fromNew := by
  simp only [CostBalance.solidary, CostBalance.excess, PluralObligation.Account.post,
    PluralObligation.Account.remaining, PluralObligation.Account.received,
    PluralObligation.Account.start, PluralObligation.Account.creditable,
    PluralObligation.Account.claimAmount, List.foldr]
  omega

structure Expense where
  actual : Nat
  ordinary : Nat

def total (read : Expense → Nat) : List Expense → Nat
  | [] => 0
  | x::xs => read x + total read xs

def rises := total (fun x => x.actual - x.ordinary)
def savings := total (fun x => x.ordinary - x.actual)
def net (xs : List Expense) := total Expense.actual xs - total Expense.ordinary xs

theorem identity (xs : List Expense) :
    rises xs + total Expense.ordinary xs = savings xs + total Expense.actual xs := by
  unfold rises savings
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total]; omega

theorem gap (xs : List Expense) : rises xs = net xs + min (rises xs) (savings xs) := by
  have := identity xs
  unfold net
  omega

def ledger (amount old next : Nat) := CostBalance.mk .article382 amount old next

theorem outstanding (xs : List Expense) (old next : Nat) :
    (ledger (rises xs) old next).solidary.remaining =
      (ledger (net xs) old next).solidary.remaining ↔
      savings xs = 0 ∨ rises xs ≤ old+next := by
  rw [(balance _).1,(balance _).1]
  simp only [ledger]
  have := gap xs
  omega

end Obligations.Audit.BookCosts
