import Audit.BookOrderFormCommonUnionCalendarObserved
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

deriving instance DecidableEq for Penalty.Clause, CalendarPaymentSanctions.FixedTerms
deriving instance DecidableEq for Specific, Arrangement, BookSanctions.Terms

abbrev Regional := String → String → Nat → Option Nominal

structure Regions (f : Regional) where
  keys : List (String × String)
  absent : ∀ a b, (a,b) ∉ keys → f a b = fun _ => none
  dates : ∀ a b, Cycle (f a b)

def empty : Regions (fun _ _ _ => none) := ⟨[],fun _ _ _ => rfl,fun _ _ => constant none⟩

def sameRegions {f g : Regional} (x : Regions f) (y : Regions g) :=
  (x.keys ++ y.keys).all fun k =>
    decide (compareDays (x.dates k.1 k.2) (y.dates k.1 k.2) = none)

theorem regions_exact {f g : Regional} (x : Regions f) (y : Regions g) :
    sameRegions x y = true ↔ f = g := by
  simp only [sameRegions,List.all_eq_true,decide_eq_true_eq,exact_days]
  constructor
  · intro h
    funext a b
    by_cases m : (a,b) ∈ x.keys ++ y.keys
    · exact h (a,b) m
    exact (x.absent a b (fun e => m (List.mem_append_of_mem_left _ e))).trans
      (y.absent a b (fun e => m (List.mem_append_of_mem_right _ e))).symm
  rintro rfl _ _
  rfl

structure RateData (r : Rates String) where
  year : Cycle r.year
  deposits : Regions r.deposits
  key : Cycle r.keyRate
  other : Regions r.otherApplicable
  divisor : Cycle r.divisor

def sameRates (a b : Rates String) (x : RateData a) (y : RateData b) :=
  decide (a.depositsFrom = b.depositsFrom ∧ a.keyFrom = b.keyFrom ∧ a.ruble = b.ruble) &&
    decide (compareDays x.year y.year = none) && sameRegions x.deposits y.deposits &&
    decide (compareDays x.key y.key = none) && sameRegions x.other y.other &&
    decide (compareDays x.divisor y.divisor = none)

theorem rates_exact (a b : Rates String) (x : RateData a) (y : RateData b) :
    sameRates a b x y = true ↔ a = b := by
  simp only [sameRates,Bool.and_eq_true,decide_eq_true_eq,exact_days,regions_exact,and_assoc]
  cases a; cases b
  simp only [Rates.mk.injEq]

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
