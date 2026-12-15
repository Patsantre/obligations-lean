import Audit.BookReserveBalance
namespace Obligations.Audit.BookReserve
open SecurityPayment
variable {K P : Type}

theorem linked [DecidableEq K] [DecidableEq P] (s : State K P) (t : Terms K P)
    (id : K) (a : DebtAccount K P) (found : s.debts.lookup id = some a)
    (ok : eligibleDebt t a.debt = true) (r m : Nat) :
    let b := min m a.remaining
    (({s with fund := s.fund.release r} : State K P).applyCredit t id m).fund =
      (s.applyCredit t id m).fund.release r ↔
      s.fund.held = 0 ∨ r = 0 ∨ b = 0 ∨ r+b ≤ s.fund.held := by
  simp [State.applyCredit, found, ok, Id.run, priority]

def file (asset : Asset Nat) (debt : Asset Nat) (basis : Basis) (release : Nat) :
    File Nat Nat :=
  { terms := { id := 1, giver := 2, holder := 3, asset, starts := ⟨0,0⟩, initial := 10,
               rules := [{debt := 4, condition := 5}], changes := [(5,.releaseUpTo release)] }
    journal := [⟨1,1,⟨1,0⟩,.receipt ⟨2,3,asset,10,.fund⟩⟩,
                ⟨1,2,⟨2,0⟩,.arises ⟨4,2,3,debt,8,basis⟩⟩,
                ⟨1,3,⟨3,0⟩,.fact 5⟩, ⟨1,4,⟨4,0⟩,.endCoverage⟩] }

def report (f : File Nat Nat) (day : Nat) :=
  match f.atTime ⟨day,0⟩ with
  | .error e => Sum.inl e
  | .ok s => Sum.inr (s.fund.held,s.fund.toReturn,s.fund.used,
      (s.debts.lookup 4).map DebtAccount.remaining)

set_option maxRecDepth 8192
theorem ordering : report (file (.money 1) (.money 1) .loss 6) 3 =
    .inr (0,6,4,some 4) := by decide
theorem close : report (file (.money 1) (.money 1) .loss 0) 4 =
    .inr (0,2,8,some 0) := by decide

end Obligations.Audit.BookReserve
