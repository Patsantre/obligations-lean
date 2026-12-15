import Audit.BookSalesJoint
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

open Events Origin
variable {a : Archive P} (ds : I → Trial a sarbash) (f : Policy P)
  (rows : List (Notice String))
local notation "S" => applyPolicy ds f
local notation "C" => books S

theorem sales105 (batch : ∀ i, Batch (books (applyPolicy ds f) i) rows) :
    let expanded := detailed rows C batch
    JointlyRealizable (simultaneous105 expanded (links expanded) (historiesFrom expanded) (ties S)) := by
  have read (i) : recorded a.journal ((C) i) :=
    ((ds i).origin _ (selection _ (ds i).valid (f (courtId (ds i).q))).1).payment
  have old := facts a.journal C read
  have expanded := lift_facts rows C batch a.journal read
  have base := (baseline_iff _ _ old).mp ((filings_exact _ _ old).mp (Events.all_choices ds f))
  exact (filings_exact _ _ expanded).mpr (from_baseline _ _ (lift_base rows C batch _ base))

end Obligations.Audit.BookFill.Sales
