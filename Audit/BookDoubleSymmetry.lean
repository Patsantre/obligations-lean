import Audit.BookDoubleOffset
namespace Obligations.Audit.BookDouble
open EarnestMoney EarnestMoney.Settlement
open Surety (Moment)
variable {K P : Type}

def economic (giver : Bool) (cash base award damages : Nat) :=
  let d := distribute giver cash base award
  d.retainedAsSanction + d.additionalSanction + damages

theorem symmetry (giver : Bool) (cash base award damages : Nat) :
    economic giver cash base award damages = award + damages := by
  cases giver <;> simp [economic,distribute] <;> omega

theorem outcomes (giver : Bool) (cash base lost : Nat) (d : Penalty.Decision) :
    (losses base lost d (some .deposit)).map (economic giver cash base d.awarded) =
      .ok (d.awarded + (lost-base)) ∧
    (losses base lost d (some .awardedSanction)).map (economic giver cash base d.awarded) =
      .ok (max d.awarded lost) := by
  rw [deposit,awarded]
  simp [Except.map,symmetry]
  omega

theorem shortfall (giver : Bool) (cash base lost award : Nat) :
    economic giver cash base award (lost - base) < lost ↔ award < min lost base := by
  rw [symmetry]
  omega

theorem same_result (giver : Bool) (cash base lost : Nat) (d : Penalty.Decision) :
    (economic giver cash base d.awarded (lost-base) =
      economic giver cash base d.awarded (lost-d.awarded)) ↔
      losses base lost d none ≠ .error .offsetBasis := by
  rw [symmetry,symmetry,Ne,gap]
  omega

theorem doubled (base lost : Nat) :
    let d := distribute false base base base
    d.returnCapital + d.additionalSanction + (lost-base) = base + max base lost := by
  simp [distribute]
  omega

end Obligations.Audit.BookDouble
