import Audit.BookEarnestTests
import Lean.Meta.Tactic.Unfold
namespace Obligations.Audit.BookDouble
open EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {K P : Type}

open Lean in
elab "settlementImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.EarnestSettlement 0 ++
    `Obligations.EarnestMoney.Settlement ++ id.getId
  return mkConst n

abbrev additional := settlementImpl% additionalLoss
def losses (base lost : Nat) (d : Penalty.Decision) (basis : Option OffsetBasis) :=
  additional {provedLoss := lost,offsetBasis := basis} base d

theorem deposit (base lost : Nat) (d : Penalty.Decision) :
    losses base lost d (some .deposit) = .ok (lost-base) := rfl
theorem awarded (base lost : Nat) (d : Penalty.Decision) :
    losses base lost d (some .awardedSanction) = .ok (lost-d.awarded) := rfl

open Lean Elab Tactic in
elab "unfoldLoss" : tactic => do
  let n := Name.num `_private.Obligations.EarnestSettlement 0 ++
    `Obligations.EarnestMoney.Settlement.additionalLoss
  liftMetaTactic1 fun g => Lean.Meta.unfoldTarget g n

theorem unchosen (base lost : Nat) (d : Penalty.Decision) :
    losses base lost d none =
      if lost - d.awarded = lost - base then .ok (lost-base) else .error .offsetBasis := by
  unfold losses additional
  unfoldLoss
  simp [Penalty.Decision.compensation,pure,Except.pure,bind,Except.bind]

theorem gap (base lost : Nat) (d : Penalty.Decision) :
    losses base lost d none = .error .offsetBasis ↔
      base ≠ d.awarded ∧ min base d.awarded < lost := by
  rw [unchosen]
  split <;> simp <;> omega

end Obligations.Audit.BookDouble
