import Audit.BookSpreadTests
import Obligations.PenaltyRecovery
namespace Obligations.Audit.BookRemedy
open Penalty

structure Model where
  rule : DamagesRule
  penalty : Nat
  loss : Nat

def base (m : Model) := m.rule.split m.penalty m.loss

def balances (offset : Bool) (a b x y : Nat) :=
  if offset then (a-x-(y-b),b-y-(x-a)) else (a-x,b-y)

def result (m : Model) (x y : Nat) :=
  let v := base m
  (m.rule.remaining v.penalty x v.damages y,m.rule.remaining v.damages y v.penalty x)

theorem formula (m : Model) (x y : Nat) :
    result m x y = balances (m.rule == .offset) (base m).penalty (base m).damages x y := by
  simp only [result,balances,DamagesRule.remaining]
  split <;> rfl

def agrees (m n : Model) :=
  let a := (base m).penalty+1
  let b := (base m).damages+1
  result m 0 0 = result n 0 0 ∧ result m a 0 = result n a 0 ∧ result m 0 b = result n 0 b

theorem exact (m n : Model) :
    agrees m n ↔ ∀ x y, result m x y = result n x y := by
  constructor
  · intro h x y
    simp only [agrees,formula] at h ⊢
    cases i : m.rule == .offset <;> cases j : n.rule == .offset <;>
      simp [i,j,balances] at h ⊢ <;> constructor <;> omega
  exact fun h => ⟨h _ _,h _ _,h _ _⟩

end Obligations.Audit.BookRemedy
