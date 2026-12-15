import Audit.BookEarlyRefusal
namespace Obligations.Audit.BookEarly
open Consistency Composition

open PerformanceTerm TimingOfSale EarlyPerformanceConsistency

open BookFill BookFill.ChargeTests BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def testAt (cal : Calendar) (p : EarlyPolicy) (safe : Bool) : Assessment History Unit :=
  ⟨⟨(Allowance.calendarDays 4 (by decide)).window cal 0,p,0,Nat.zero_le _,0,false,safe⟩,⟨4,0⟩,⟨4,0⟩,()⟩

theorem admissible_test (cal : Calendar) (p : EarlyPolicy) (safe : Bool) :
    early.admissible (testAt cal p safe) := ⟨rfl,Nat.le_refl _,Nat.zero_le _⟩

variable (y : Block.values (tillBlock counter))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Solved" => Block.solved T sarbash (tillBlock counter) (tillSource counter) y

theorem counter_values (h : Solved) :
    (y .early).timing = .earlyWithoutRight ∧ (y .early).stillDue = true ∧
    (y .early).reviewRefusal = true ∧
    early.gap (BookCash.hearing counter.file counter.refusal) .breachOfGoodFaith := by
  have eq := forced (BookCash.hearing counter.file counter.refusal) (y .early) (h .early)
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem compare_counter (h : Solved) (cal : Calendar) (p : EarlyPolicy) (safe : Bool) :
    Witness early (testAt cal p safe) (y .early) ↔
      4 ∉ cal.closedDays ∧ p.permits = false ∧ safe = true := by
  have eq : (y .early) = (⟨.earlyWithoutRight,true,true⟩ : Outcome) := by
    exact forced (BookCash.hearing counter.file counter.refusal) (y .early) (h .early)
  have lo := (cal.firstOpenAtOrAfter 4).1
  have openDay : cal.lastDay 4 ≤ 4 ↔ 4 ∉ cal.closedDays :=
    (show cal.lastDay 4 ≤ 4 ↔ cal.lastDay 4 = 4 from by omega).trans (BookClock.open_exact cal 4)
  rw [exact_result _ (admissible_test ..),eq]
  cases k : p.permits <;> cases safe <;>
    simp [answer,testAt,EarlyPerformanceConsistency.review,classify,Allowance.window,Window.extendEnd,k,openDay]

end Obligations.Audit.BookEarly
