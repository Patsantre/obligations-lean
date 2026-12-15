import Audit.BookSetoffIntakeTests
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

open Examples
open BookCashOffsetTests (barred)

def altered : Evidence String Unit :=
  {evidence with basis := {evidence.basis with id := "other"}}

def base := ChargeTests.finish true true true true .deathFirst
def changed := {barred with basis := altered.basis}

theorem rechecked : replay base altered = .ok (some changed) := by rfl

def results (i : Idx) := if i.2 then changed else barred
def versions (i : Idx) := replace (paperwork i) (results i)
def sources (i : Idx) := if i.2 then altered else evidence

theorem separate (i : Idx) : supported (versions i).fin (sources i) := by
  rw [← supported_exact,exact_check]
  rcases i with ⟨n,b⟩
  cases b
  · exact ⟨⟨BookCashRaceTests.t,rfl,rfl⟩,(BookSetoffNotice.source true true true true .deathFirst).1.2.2.2⟩
  · exact ⟨⟨BookCashRaceTests.t,rfl,rfl⟩,rechecked⟩

theorem split105 : solution versions (locked false) Prod.snd sources := by
  refine ⟨any_import results,separate,(index_exact _ _).mpr ?_⟩
  intro i j eq
  change results i = results j
  simp [results,eq]

theorem clash105 : ¬solution versions (locked false) version sources := by
  intro h
  have eq := (index_exact _ _).mp h.2.2 (15,false) (15,true) rfl
  have bad := congrArg (fun o => o.basis.id) eq
  exact (by decide : "возврат аванса" ≠ "other") bad

theorem bank_court : ¬solution paperwork (locked true) version attached :=
  fun h => original_conflict h.1
end Obligations.Audit.BookSetoffIntake
