import Audit.BookOrderFormCommonUnionCalendarBoundary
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

open PaymentAllocation
variable {Id Party Item BankId Label : Type} [DecidableEq Id] [DecidableEq BankId]
  {sale : PaymentAllocation.Sales Id Party Item}

local notation "Day" => InterestForUse.Day

def bound : List Nat → Nat
  | [] => 0
  | n :: ns => max (n+1) (bound ns)

theorem below (ls : List Nat) (i : Nat) (m : i ∈ ls) : i < bound ls := by
  induction ls with
  | nil => contradiction
  | cons n ns ih =>
    rw [bound]
    rcases List.mem_cons.mp m with e|h
    · omega
    have := ih h
    omega

variable (rs : List (SharedRateCalendar.Record sale BankId Label)) (outside : Day) (f : Nat → Day)
def daysSeen := rs.bind SharedRateCalendar.days
def restrictDays (n : Nat) : Day := if n ∈ daysSeen rs then f n else outside

def restricted : Cycle (restrictDays rs outside f) := by
  refine ⟨bound (daysSeen rs),1,by decide,?_⟩
  intro i h
  have off (j : Nat) (k : i ≤ j) : j ∉ daysSeen rs := by
    intro m
    have := below _ _ m
    omega
  simp [restrictDays,off i (Nat.le_refl _),off (i+1) (by omega)]

theorem result_same (r : SharedRateCalendar.Record sale BankId Label) (m : r ∈ rs) :
    SharedRateCalendar.result r (restrictDays rs outside f) = SharedRateCalendar.result r f := by
  apply SharedRateCalendar.result_local
  intro d h
  exact if_pos ((Composition.member_bind ..).mpr ⟨r,m,h⟩)

def allConfirmed := ∀ r ∈ rs, SharedRateCalendar.result r f = .ok (some true)

theorem finite_witness (outside : Day) :
    (∃ g, allConfirmed rs g) ↔
      ∃ g, allConfirmed rs g ∧ Nonempty (Cycle g) ∧ ∀ i, i ∉ daysSeen rs → g i = outside := by
  constructor
  · rintro ⟨g,good⟩
    exact ⟨restrictDays rs outside g,
      fun r m => (result_same rs outside g r m).trans (good r m),
      ⟨restricted rs outside g⟩,fun _ h => if_neg h⟩
  exact fun ⟨g,good,_⟩ => ⟨g,good⟩

def replay (data : List (Nat × Day)) (i : Nat) :=
  ((Timeline.Rival.Table.lookup i data).getD outside)

def extract := (OrderAudit.distinct (daysSeen rs)).map (fun i => (i,f i))

theorem replay_eq : replay outside (extract rs f) = restrictDays rs outside f := by
  funext i
  have lookup (ns : List Nat) : Timeline.Rival.Table.lookup i (ns.map (fun d => (d,f d))) =
      if i ∈ ns then some (f i) else none := by
    induction ns with
    | nil => simp [Timeline.Rival.Table.lookup]
    | cons n ns ih =>
      by_cases e : i = n
      · subst n; simp [Timeline.Rival.Table.lookup]
      simp [Timeline.Rival.Table.lookup,e,ih]
  unfold replay extract restrictDays
  rw [lookup]
  simp only [OrderAudit.member]
  split <;> rfl

theorem finite_data (outside : Day) :
    (∃ g, allConfirmed rs g) ↔
      ∃ data : List (Nat × Day), data.map Prod.fst = OrderAudit.distinct (daysSeen rs) ∧
        allConfirmed rs (replay outside data) := by
  constructor
  · rintro ⟨g,good⟩
    refine ⟨extract rs g,by simp [extract,List.map_map,Function.comp_def],?_⟩
    rw [replay_eq]
    exact fun r m => (result_same rs outside g r m).trans (good r m)
  exact fun ⟨data,_,good⟩ => ⟨_,good⟩

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
