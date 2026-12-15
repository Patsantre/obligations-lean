import Audit.BookEarnestCutsFile
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def capital (n : Nat) : Fund := {received := n,held := n,balanced := by simp}
def account (n : Nat) : DebtAccount Nat Nat := {debt := ⟨17,1,2,.money 7,n,.payment⟩}
def state (n bank : Nat) : State Nat Nat :=
  {fund := capital n,debts := [(17,account bank)]}

def commutes (n bank r : Nat) :=
  let s := state n bank
  let t := (security true 30 r).terms
  ({s with fund := s.fund.release r}.applyCredit t 17 bank).fund =
    (s.applyCredit t 17 bank).fund.release r

theorem order (n bank r : Nat) :
    commutes n bank r ↔ n = 0 ∨ r = 0 ∨ bank = 0 ∨ r + bank ≤ n := by
  have h := BookReserve.linked (state n bank) (security true 30 r).terms 17
    (account bank) (by simp [state,List.lookup]) (by simp [account,eligibleDebt,security]) r bank
  have e : (account bank).remaining = bank := by
    change bank - 0 = bank
    rfl
  simp only [e,Nat.min_self] at h
  exact h

theorem trace (b : Bool) (calendar : Nat → InterestForUse.Day)
    (rounding : CurrencyClause.Rounding) :
    (security b 30 6).interestThrough 48 calendar rounding = .ok ⟨0,0⟩ := by
  have ok : ((security b 30 6).history (.endOfDay 48)).toOption.isSome := by cases b <;> decide
  let h := ((security b 30 6).history (.endOfDay 48)).toOption.get ok
  have read : (security b 30 6).history (.endOfDay 48) = .ok h := by cases b <;> rfl
  rw [BookSecurityGaps.noInterest _ _ _ _ h read rfl]
  cases b <;> rfl

def small := BookReserve.report (BookReserve.file (.money 1) (.money 1) .loss 0) 4

theorem closure (u : Nat) :
    small = .inr (0,u,8,some 0) ↔ u = 2 := by
  unfold small
  rw [BookReserve.close]
  simp [eq_comm]

def leftOver (free bank loss : Nat) (first : Bool) : Nat × Nat :=
  if first then (bank-free,loss-(free-bank)) else (bank-(free-loss),loss-free)

theorem exactTotal (free bank loss : Nat) (first : Bool) :
    (leftOver free bank loss first).1 + (leftOver free bank loss first).2 =
      bank + loss - free := by
  cases first <;> simp [leftOver] <;> omega

theorem distinguish (free bank loss : Nat) :
    leftOver free bank loss true = leftOver free bank loss false ↔
      free = 0 ∨ bank = 0 ∨ loss = 0 ∨ bank + loss ≤ free := by
  simp [leftOver]
  omega

theorem agree (n bank loss r : Nat) :
    leftOver (n-r) bank loss true = leftOver (n-r) bank loss false ↔
      commutes (n-r) loss bank := by
  rw [order,distinguish]

end Obligations.Audit.BookEarnestCuts
