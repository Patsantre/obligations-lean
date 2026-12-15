import Audit.BookOrderFormCommonUnionCalendarCourtObstruction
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

variable (ss : List (Sketch P))
local notation "candidates" => witnesses rows courts parts req ids cover positions extra face ss
variable {Q : Type} (holds : Q → Amounts → Prop)

def satisfies (rule : Amounts → Prop) :=
  ∃ vs : List (Voucher P), aligned agrees ss (vs.map Voucher.ref) ∧ okFor vs ∧ rule (answer vs)
local notation "joint" => satisfies rows courts parts req ids positions extra face ss

theorem sufficientList (rule : Amounts → Prop) :
    joint rule ↔ ∃ a ∈ (candidates).map answer, rule a := by
  constructor
  · rintro ⟨vs,h,ok,pass⟩
    exact ⟨_,(joint105 ..).mpr ⟨vs,h,ok,rfl⟩,pass⟩
  rintro ⟨a,m,pass⟩
  obtain ⟨vs,h,ok,rfl⟩ := (joint105 ..).mp m
  exact ⟨vs,h,ok,pass⟩

theorem simultaneous105 :
    joint (fun a => ∀ q, holds q a) ↔
      ∀ qs : List Q, qs.length ≤ (candidates).length → joint (fun a => ∀ q ∈ qs, holds q a) := by
  simp only [sufficientList rows courts parts req ids cover positions extra face ss]
  have h := bounded holds ((candidates).map answer)
  rw [List.length_map] at h
  exact h

def decideTogether (test : Q → Amounts → Bool) (qs : List Q) :=
  (candidates).any fun vs => qs.all fun q => test q (answer vs)

theorem decideTogether105 (test : Q → Amounts → Bool) (qs : List Q) :
    decideTogether rows courts parts req ids cover positions extra face ss test qs = true ↔
      joint (fun a => ∀ q ∈ qs, test q a = true) := by
  rw [sufficientList _ _ _ _ _ cover _ _ _ _]
  simp only [decideTogether,List.any_eq_true,List.all_eq_true,List.mem_map]
  constructor
  · rintro ⟨vs,m,h⟩
    exact ⟨_,⟨vs,m,rfl⟩,h⟩
  rintro ⟨_,⟨vs,m,rfl⟩,h⟩
  exact ⟨vs,m,h⟩

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
