import Audit.BookOrderFormCommonUnionCalendarCourtRates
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

abbrev Adjustment := Bool → Nat → Moment → Nat → Except (Damages.DefaultInterest.Issue String) Nat
abbrev Point := Bool × Nat × Moment × Nat

def value (f : Adjustment) (p : Point) := f p.1 p.2.1 p.2.2.1 p.2.2.2

structure Changes (f : Adjustment) where
  points : List Point
  unchanged : ∀ p, p ∉ points → value f p = .ok p.2.2.2

local instance : DecidableEq (Except (Damages.DefaultInterest.Issue String) Nat) := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

def sameChanges {f g : Adjustment} (x : Changes f) (y : Changes g) :=
  (x.points ++ y.points).all fun p => decide (value f p = value g p)

theorem changes_exact {f g : Adjustment} (x : Changes f) (y : Changes g) :
    sameChanges x y = true ↔ f = g := by
  simp only [sameChanges,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext a b c d
    let p : Point := (a,b,c,d)
    by_cases m : p ∈ x.points ++ y.points
    · exact h p m
    exact (x.unchanged p (fun e => m (List.mem_append_of_mem_left _ e))).trans
      (y.unchanged p (fun e => m (List.mem_append_of_mem_right _ e))).symm
  rintro rfl _ _
  rfl

def Optional {T : Type} (C : T → Type) : Option T → Type
  | none => Unit
  | some t => C t

def compareOption {T : Type} {C : T → Type}
    (cmp : ∀ {a b}, C a → C b → Bool) (exactCmp : ∀ {a b} (x : C a) (y : C b),
      cmp x y = true ↔ a = b) (a b : Option T) (x : Optional C a) (y : Optional C b) :
    Decidable (a = b) := by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (by intro h; contradiction)
  · exact isFalse (by intro h; contradiction)
  · exact decidable_of_iff _ ((exactCmp x y).trans ⟨fun h => congrArg some h,Option.some.inj⟩)

abbrev Special := Specific String × (Nat → Option Nominal)
def SpecialData (s : Special) := Cycle s.2
def sameSpecial {a b : Special} (x : SpecialData a) (y : SpecialData b) :=
  decide (a.1 = b.1) && decide (compareDays x y = none)

theorem special_exact {a b : Special} (x : SpecialData a) (y : SpecialData b) :
    sameSpecial x y = true ↔ a = b := by
  simp only [sameSpecial,Bool.and_eq_true,decide_eq_true_eq,exact_days]
  exact ⟨fun ⟨h,k⟩ => Prod.ext h k,fun e => by rw [e]; simp⟩

end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
