import Audit.BookOrderLiteral
import Audit.BookOrderTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline.Portfolio
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed)
local notation "J" => Archive.journal (eventFile policy delta true true)

def two (q : Nat) (i : Bool) :=
  if i then {raw with deal := {raw.deal with deal := "Б",buyer := "Ю",quantity := q}}
  else raw

theorem repeated :
    checkBook J (receipts true) one [(),()] = some true := by rfl

theorem faithful105 (f : Policy String) :
    faithful (sample delta true true) f one [(),()] :=
  (literal105 _ _ _ _ (sample_filed delta true true f)
    (by intro i; cases i; simp)).mp (by rfl)

theorem repeated105 (f : Policy String) :
    viable (sample delta true true) f one [(),()] :=
  (competition105 _ _ _ _ (sample_filed delta true true f)
    (by intro i; cases i; simp)).mp (repeated delta)

example : (entry J (receipts true) (two 201) false).map lotOf = some ⟨800,600⟩ := by rfl
example : (entry J (receipts true) (two 201) true).map lotOf = some ⟨800,201⟩ := by rfl

example : checkBook {J with sales := []} (receipts true) one [()] = none := by rfl

example : test 100 [⟨100,20⟩,⟨60,40⟩,⟨40,20⟩] = true ∧
    test 100 [⟨100,20⟩,⟨60,40⟩,⟨40,21⟩] = false := by decide
end Timeline.Portfolio
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
