import Audit.BookOrderFormCommonUnionJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union

structure Fragment (P : Type) where
  reports : List S
  differences : Sheet P

def install (core : Archive P) (part : Fragment P) : Archive P :=
  ⟨⟨core.journal.payments,part.reports⟩,core.banks,core.courts,part.differences⟩

attribute [local instance] bankEq sheetEq instDecidableEqS
variable (core : Archive P) (parts : I → Fragment P) (req : I → Request P B)
  (early : Early) (xs : I → Loaded P B) (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "pieces" => fun i => install core (parts i)

def splice := install core
  ⟨sales (ids.bind fun i => (parts i).reports),
   OrderAudit.distinct (ids.bind fun i => (parts i).differences)⟩

theorem keeps (cover : ∀ i, i ∈ ids) (i : I) :
    Includes (install core (parts i)) (splice core parts ids) := by
  have inc := included pieces ids i (cover i)
  exact ⟨fun _ h => h,fun _ h => (OrderAudit.member ..).mpr (inc.sales _ h),
    fun _ h => h,fun _ h => h,fun _ h => (OrderAudit.member ..).mpr (inc.amounts _ h)⟩

theorem splice_exact (cover : ∀ i, i ∈ ids) (own : original rows pieces req early xs) :
    complete rows (splice core parts ids) req early xs ↔ possible rows pieces req early xs := by
  constructor
  · exact fun h => ⟨_,keeps core parts ids cover,h⟩
  intro h i
  have combinedOk := combine _ _ _ _ _ _ cover own ((criterion _ _ _ _ _ _ cover own).mp h)
  have old := (own i).2
  have fresh := (combinedOk i).2
  exact transfer _ _ _ _ _ _ (own i)
    ⟨old.paymentIn,fresh.saleIn,old.bankIn,old.courtIn,fresh.amountIn⟩

theorem unchanged (i : I) (a b : Fragment P) (x y : Loaded P B)
    (left : supported rows (install core a) (req i) early x)
    (right : supported rows (install core b) (req i) early y) : x = y := by
  obtain ⟨⟨f,link,g⟩,_⟩ := left
  obtain ⟨⟨f',link',g'⟩,_⟩ := right
  have e : f = f' := Option.some.inj (((expand_exact (install core a) _ _).mpr link).symm.trans
    ((expand_exact (install core b) _ _).mpr link'))
  subst f'
  exact Option.some.inj (((load_exact ..).mpr ((grounds_exact ..).mpr g)).symm.trans
    ((load_exact ..).mpr ((grounds_exact ..).mpr g')))

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
