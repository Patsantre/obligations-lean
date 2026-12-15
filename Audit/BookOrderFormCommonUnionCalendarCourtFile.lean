import Audit.BookOrderFormCommonUnionCalendarCourtRecord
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

def readFile (cs : List (Certified P)) (file : File P) := rawFile (cs.map Certified.entry) file

variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)


def consolidate := assembleFiles (courtRows (ids.bind courts)) parts ids

theorem consolidate_eq : consolidate courts parts ids = combined sources ids := by
  rw [consolidate,assembled,courts_exact,map_rows]
  rfl

theorem keep (cover : ∀ i, i ∈ ids) (i : I) :
    Includes (readFile (courts i) (parts i)) (consolidate courts parts ids) := by
  rw [consolidate_eq]
  exact includes_all sources ids cover i

theorem assemble_exact (cover : ∀ i, i ∈ ids) (own : original rows sources req early xs) :
    complete rows (consolidate courts parts ids) req early xs ↔ possible rows sources req early xs := by
  constructor
  · exact fun h => ⟨_,keep courts parts ids cover,h⟩
  intro h
  rw [consolidate_eq]
  exact combine _ _ _ _ _ _ cover own ((criterion _ _ _ _ _ _ cover own).mp h)

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
