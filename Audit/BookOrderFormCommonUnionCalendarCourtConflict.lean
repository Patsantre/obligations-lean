import Audit.BookOrderFormCommonUnionCalendarCourtSchedule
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
variable (courts : I → List (Certified P)) (parts : I → File P)
  (req : I → Request P B) (early : Early) (xs : I → Loaded P B)
  (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "sources" => fun i => readFile (courts i) (parts i)

def pair (i j : I) (b : Bool) := if b then j else i
def pairDb (i j : I) :=
  consolidate (courts ∘ pair i j) (parts ∘ pair i j) [false,true]

def clash (p : I × I) :=
  !(fetch rows (pairDb courts parts p.1 p.2) (req p.1) early).isSome

theorem pair_exact (own : original rows sources req early xs) (i j : I) :
    clash rows courts parts req early (i,j) = false ↔
      Safe (readFile (courts j) (parts j)) early (xs i) := by
  let db := fun b => readFile (courts (pair i j b)) (parts (pair i j b))
  have e : pairDb courts parts i j = combined db [false,true] := consolidate_eq ..
  have inc (b : Bool) := includes_all db [false,true] (by intro k; cases k <;> simp) b
  have neg (b : Bool) : (!b) = false ↔ b = true := by cases b <;> decide
  simp only [clash,neg,e,Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,h⟩
    have right := (fetch_exact ..).mp h
    have eq := unchangedIn rows early _ _ (inc false) _ _ _ (own i) right
    subst y
    exact necessary _ _ _ right.2 _ (inc true)
  intro ok
  have good (b : Bool) : Safe (db b) early (xs i) := by
    cases b
    · exact necessary _ _ _ (own i).2 _ ⟨fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h,fun _ h => h⟩
    · exact ok
  exact ⟨xs i,(fetch_exact ..).mpr (transfer _ _ _ _ _ _ (own i)
    (sufficient _ _ _ _ (included db [false,true] false (by simp)) (own i).2 (safe_all _ _ _ _ good)))⟩

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
