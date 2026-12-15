import Audit.BookCoercionGlobal
import Audit.BookCoercionAward
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings

open PersonalLiquidationConsistency (Sequence)

theorem boundary (part objected intact yes : Bool) (seq : Sequence) :
    primary part objected intact yes seq 0 ∧ primary part objected intact yes seq 30 ∧
    ¬ primary part objected intact yes seq (-1) ∧ ¬ primary part objected intact yes seq 31 := by
  simp only [author105]
  decide

theorem incompatible_label (y : Block.values (workBlock String)) :
    ¬ (checkedWork .author y ∧ checkedWork .hypotheticalOrder y) := by
  rintro ⟨h,k⟩
  have bad : (0 : Nat) = 9 := h.1.symm.trans k.1
  cases bad

theorem default_author (part objected intact yes : Bool) (seq : Sequence) (delta : Int) :
    plan .author part objected intact yes seq delta ↔
      wholeCase part objected intact yes seq delta := Iff.rfl

def painting : Case String String :=
  ⟨⟨⟨"продавец","покупатель",.perform "передать картину"⟩,5,.fulfilled ⟨14,true⟩⟩,
    10,⟨True,False,False⟩,fun _ => False,True⟩

theorem painting_basis : painting.BasisForOrder :=
  ⟨⟨⟨by decide,by change 10 < 14; decide⟩,fun ⟨_,bad⟩ => bad⟩,trivial,fun h => h.1⟩

def order : CourtRecord painting :=
  .periodicAward painting_basis trivial 10 (by decide) 3 (by decide)

theorem painting_stops :
    order.accrued 10 = 0 ∧ order.accrued 11 = 3 ∧ order.accrued 14 = 12 ∧
    ∀ day, 14 ≤ day → order.accrued day = 12 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro day late
  change 3 * (min day 14 - 10) = 12
  rw [Nat.min_eq_right late]

theorem strict_gain :
    threshold painting.obligation.history 10 [⟨11,2⟩,⟨16,11⟩] = some 3 ∧
    threshold painting.obligation.history 10 [⟨11,2⟩,⟨16,12⟩] = some 4 ∧
    threshold painting.obligation.history 10 [⟨10,0⟩] = none := by decide

theorem independent (ordinary : Prop) : BothMonetaryGrounds order 14 ordinary ↔ ordinary :=
  and_iff_right (by change 0 < 12; decide)

end Obligations.Audit.BookCoercion
