import Audit.BookEarnestCutsInverse
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def second (d : Nat) : DebtAccount Nat Nat := {debt := ⟨101,1,2,.money 7,d,.loss⟩}
def ledger (first : Bool) (n bank loss : Nat) :=
  let s : State Nat Nat := {fund := capital n,debts := [(17,account bank),(101,second loss)]}
  let t := (security first loss 0).terms
  if first then (s.applyCredit t 17 bank).applyCredit t 101 loss
  else (s.applyCredit t 101 loss).applyCredit t 17 bank

def balances (s : State Nat Nat) :=
  ((s.debts.lookup 17).map DebtAccount.remaining,(s.debts.lookup 101).map DebtAccount.remaining)

theorem posting (first : Bool) (n b d : Nat) :
    balances (ledger first n b d) =
      (some (leftOver n b d first).1,some (leftOver n b d first).2) := by
  cases first
  · change (some (b - (0 + (0 + min (n - min n (min d d)) (min b b)) + 0 - 0)),
      some (d - (0 + (0 + min n (min d d)) + 0 - 0))) = _
    simp [leftOver]
    omega
  · change (some (b - (0 + (0 + min n (min b b)) + 0 - 0)),
      some (d - (0 + (0 + min (n - min n (min b b)) (min d d)) + 0 - 0))) = _
    simp [leftOver]
    omega

theorem conserved (first : Bool) (n b d : Nat) :
    (ledger first n b d).fund.used + (leftOver n b d first).1 +
      (leftOver n b d first).2 = b+d := by
  rw [Nat.add_assoc,exactTotal]
  cases first
  · change 0 + min n (min d d) + min (n - min n (min d d)) (min b b) + _ = _
    omega
  · change 0 + min n (min b b) + min (n - min n (min b b)) (min d d) + _ = _
    omega

def feasible (original first : Bool) (x y : Nat) :=
  ∃ r, r ≤ 40 ∧ balances (ledger first (40-r) 17 (damage original)) = (some x,some y)

theorem linked (original first : Bool) (x y : Nat) :
    feasible original first x y ↔ possible original first x y := by
  have eq (z : Nat × Nat) : z = (x,y) ↔ z.1 = x ∧ z.2 = y := by cases z; simp
  simp only [feasible,possible,predicted,posting,Prod.mk.injEq,Option.some.injEq,eq]

end Obligations.Audit.BookEarnestCuts
