import Audit.BookOrderFormCommonUnionCalendarRun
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

def late (n : Nat) (i : Nat) := decide (i ≠ n)
def lateCycle (n : Nat) : Cycle (late n) := by
  refine ⟨n+1,1,by decide,?_⟩
  intro i h
  simp [late,show i ≠ n by omega,show i+1 ≠ n by omega]

theorem no_fixed_limit (bound : Nat) :
    ∃ f g : Nat → Bool, Nonempty (Cycle f) ∧ Nonempty (Cycle g) ∧
      (∀ i, i < bound → f i = g i) ∧ f ≠ g := by
  refine ⟨fun _ => true,late bound,⟨constant true⟩,⟨lateCycle bound⟩,?_,?_⟩
  · intro i h
    simp [late,show i ≠ bound by omega]
  intro eq
  have := congrFun eq bound
  simp [late] at this

theorem catches (bound : Nat) : compareDays (constant true) (lateCycle bound) = some bound := by
  cases h : compareDays (constant true) (lateCycle bound) with
  | none =>
    have eq := congrFun ((exact_days ..).mp h) bound
    simp [late] at eq
  | some i =>
    obtain ⟨_,ne,_⟩ := first _ _ _ _ h
    by_cases e : i = bound
    · rw [e]
    simp [late,e] at ne

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
