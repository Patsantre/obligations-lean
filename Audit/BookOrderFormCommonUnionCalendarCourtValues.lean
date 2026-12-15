import Audit.BookOrderFormCommonUnionCalendarCourtDerived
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
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)

variable (positions : I → Position P) (extra : List (Offer P)) (face : DebtId → Nat)
  (docs : List (Voucher P))
local notation "derived" => flags (docs.map Voucher.ref)
variable (rs : List (Vouchers.Record P)) (debt : DebtId) (time : Moment) (area : Subsidiary.Portion)

def values := Court.answers rows courts parts req (flags rs) ids cover positions extra face rs debt time area

theorem values105 (n : Nat) :
    (∃ ns, values rows courts parts req ids cover positions extra face rs debt time area =
      some ns ∧ n ∈ ns) ↔
      ∃ e ys, original rows sources req e ys ∧ ∃ a, (∀ i, Includes (readFile (courts i) (parts i)) a) ∧
        ∃ vs : List (Voucher P), vs.map Voucher.ref = rs ∧
          validIn rows req e ys ids positions extra face vs a ∧
          Vouchers.Distribution.amountAt debt time area vs = n := by
  unfold values
  rw [Court.answers105]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨e,ys,own,a,inc,vs,rfl,good,m⟩
  obtain ⟨base,ok⟩ := reconstruct rows courts parts req e ys ids positions extra face vs cover a own good
  exact ⟨ys,base,a,inc,vs,rfl,ok,m⟩

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
