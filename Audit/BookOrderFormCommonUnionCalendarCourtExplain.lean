import Audit.BookOrderFormCommonUnionCalendarCourtReduce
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

local notation "okFor" => realizable rows courts parts req ids positions extra face
open Vouchers.Distribution

variable (ss : List (Sketch P)) {Q : Type} (test : Q → Amounts → Bool)
local notation "poolOf" =>
  List.map answer (witnesses rows courts parts req ids cover positions extra face ss)
local notation "joint" => satisfies rows courts parts req ids positions extra face ss

def explain (qs : List Q) := diagnose test poolOf qs

theorem explain105 (qs : List Q) :
    explain rows courts parts req ids cover positions extra face ss test qs = none ↔
      joint (acceptsAll test qs) := by
  rw [explain,diagnose_exact,sufficientList _ _ _ _ _ cover _ _ _ _]

theorem irreducible105 (qs conflict : List Q)
    (h : explain rows courts parts req ids cover positions extra face ss test qs = some conflict) :
    (∀ q ∈ conflict, q ∈ qs) ∧ ¬ joint (acceptsAll test conflict) ∧
    ∀ q ∈ conflict, joint (fun a => ∀ r ∈ conflict, r ≠ q → test r a = true) := by
  simp only [sufficientList rows courts parts req ids cover positions extra face ss]
  exact irreducible test poolOf qs conflict h

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
