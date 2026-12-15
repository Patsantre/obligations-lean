import Audit.BookReserveTests
namespace Obligations.Audit.BookAsset
open SecurityPayment
variable {K P : Type}

variable [DecidableEq K] [DecidableEq P]
def compatible (a : Asset K) (b : Basis) : Prop :=
  match a with
  | .money _ => b ≠ .delivery
  | .individual _ => False
  | _ => b = .delivery

theorem admissible (t : Terms K P) (d : Debt K P) :
    eligibleDebt t d = true ↔ d.debtor = t.giver ∧ d.creditor = t.holder ∧
      d.asset = t.asset ∧ compatible d.asset d.basis := by
  cases h : d.asset <;> cases b : d.basis <;>
    simp [eligibleDebt,h,b,compatible,and_assoc]

theorem decreases (s : State K P) (t : Terms K P) (id : K) (m : Nat) :
    (s.applyCredit t id m).fund.held < s.fund.held ↔
      0 < s.fund.held ∧ 0 < m ∧ ∃ a, s.debts.lookup id = some a ∧
        eligibleDebt t a.debt = true ∧ 0 < a.remaining := by
  cases h : s.debts.lookup id with
  | none => simp [State.applyCredit, h, Id.run]
  | some a =>
    cases ok : eligibleDebt t a.debt <;>
      simp [State.applyCredit,h,ok,Id.run,Fund.use,Security.draw] <;> omega

end Obligations.Audit.BookAsset
