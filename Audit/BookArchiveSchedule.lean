import Audit.BookArchiveInverse
import Audit.BookOrderCompactEnum
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Sales.Timed.OrderAudit
open Sales.Timed.OrderAudit.FromForm.Common.Union
namespace Family
variable (ps : I → Packet P B) (vs : I → Result String P)

abbrev Clock := Nat × Nat
def row (clock : I → Clock) (i : I) := event (ps i) (vs i) (clock i).1 (clock i).2
def visible (i : I) := Events.available (debtOf (ps i).p) (ps i).cut (ps i).day
def schedule (clock : I → Clock) := ∀ i,
  visible ps i (row ps vs clock i) = true ∧
  ∀ j, visible ps i (row ps vs clock j) = true →
    row ps vs clock j = row ps vs clock i ∨ (clock j).2 < (clock i).2

theorem readClock (a : Archive P) (h : ∀ i, recordedIn (ps i) (vs i) a) :
    ∃ clock, schedule ps vs clock ∧ ∀ i, row ps vs clock i ∈ a.journal.sales := by
  let s := fun i => Classical.choose (h i).2.2.2.1
  have law (i) := Classical.choose_spec (h i).2.2.2.1
  let clock := fun i => ((s i).sold.withinDay,(s i).reported)
  have eq (i) : row ps vs clock i = s i := by
    have a₁ := (winner _ _ _ _ _ (law i).1).2.1
    have e : (s i).debt = debtOf (ps i).p := (of_decide_eq_true a₁).1
    have b : saleOK (ps i) (vs i) (s i) := (law i).2
    unfold saleOK at b
    unfold row event
    dsimp only [clock]
    rw [← e,← b.1,← b.2.1,← b.2.2]
  have mem (i) : row ps vs clock i ∈ a.journal.sales := by
    rw [eq]
    exact (winner _ _ _ _ _ (law i).1).1
  refine ⟨clock,?_,mem⟩
  intro i
  rw [eq]
  obtain ⟨_,m,g⟩ := winner _ _ _ _ _ (law i).1
  exact ⟨m,fun j v => g _ (mem j) v⟩


variable (ids : List I)
def cap := ids.foldr (fun i n => max ((ps i).cut.withinDay + 1) n) 0

theorem bound (i : I) (m : i ∈ ids) : (ps i).cut.withinDay < cap ps ids := by
  induction ids with
  | nil => cases m
  | cons j js ih =>
    change _ < max _ (cap ps js)
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_max_left _ _
    exact Nat.lt_of_lt_of_le (ih e) (Nat.le_max_right _ _)

def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

theorem included (i n : Nat) (h : i ≤ n) : i ∈ through n := by
  induction n with
  | zero => simp [through,show i = 0 by omega]
  | succ n ih =>
    rw [through,List.mem_cons]
    by_cases e : i = n+1
    · exact .inl e
    exact .inr (ih (by omega))

def options (i : I) : List Clock :=
  (through (cap ps ids)).bind fun slot =>
    (through (ps i).day).map fun day => (slot,day)

def truncate (clock : I → Clock) (i : I) := (min (clock i).1 (cap ps ids),(clock i).2)

theorem reduce (cover : ∀ i, i ∈ ids) (clock : I → Clock) (h : schedule ps vs clock) :
    schedule ps vs (truncate ps ids clock) ∧ ∀ i, truncate ps ids clock i ∈ options ps ids i := by
  have vis (i j) : visible ps i (row ps vs (truncate ps ids clock) j) = true ↔
      visible ps i (row ps vs clock j) = true := by
    have limit := bound ps ids i (cover i)
    simp [visible,Events.available,row,event,truncate,Surety.Moment.before]
    omega
  constructor
  · intro i
    refine ⟨(vis i i).mpr (h i).1,?_⟩
    intro j e
    rcases (h i).2 j ((vis i j).mp e) with same|lt
    · left
      exact congrArg (fun s : Events.Sale String =>
        {s with sold := {s.sold with withinDay := min s.sold.withinDay (cap ps ids)}}) same
    exact .inr lt
  intro i
  have time : (clock i).2 ≤ (ps i).day := (of_decide_eq_true (h i).1).2.2.2.1
  apply (Composition.member_bind ..).mpr
  exact ⟨_,included (min (clock i).1 (cap ps ids)) _ (Nat.min_le_right _ _),
    List.mem_map.mpr ⟨_,included _ _ time,rfl⟩⟩
end Family
end Obligations.Audit.BookFill.ArchiveIntake
