import Audit.BookOrderFormCommonMerge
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
variable (ar : Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ds : I → Draft ar rows)

variable (ids : List I) (cover : ∀ i, i ∈ ids) (positions : I → Position P)
  (extra : List (Offer P)) (face : DebtId → Nat) (docs : List (Voucher P))
  (policy : Policy P)

theorem can_replace (ts : Sheet P) (pass : run rows (replaceAmounts ar ts) req early ids cover
    positions extra face docs = some true) :
    run rows (merge ar req ids) req early ids cover positions extra face docs = some true := by
  obtain ⟨ys,e,h⟩ := Option.bind_eq_some.mp pass
  have good := (gather_exact ..).mp e
  have all := (merge_exact rows ar req early ys ids cover).mpr
    ⟨fun i => ⟨ts,good i⟩,agree _ _ _ _ _ good⟩
  exact Option.bind_eq_some.mpr ⟨ys,(gather_exact ..).mpr all,h⟩

theorem common105 :
    run rows (merge ar req ids) req early ids cover positions extra face docs = some true ↔
      ∃ ts, ∃ ys, complete rows (replaceAmounts ar ts) req early ys ∧
        ∃ drafts : I → Draft (replaceAmounts ar ts) rows,
          builtAll rows (replaceAmounts ar ts) early ys drafts ∧ certifiedAll drafts (lotKey ys) ∧
          ∀ f, fits rows (replaceAmounts ar ts) early ys drafts ids positions extra face docs f := by
  constructor
  · intro pass
    exact ⟨(merge ar req ids).amounts,(portfolio105 ..).mp pass⟩
  rintro ⟨ts,ok⟩
  exact can_replace rows ar req early ids cover positions extra face docs ts
    ((portfolio105 ..).mpr ok)

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
