import Audit.BookTriggerRights
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => exchangeBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure RecordSet where
  events : List Trigger
  rows : List Request

def compare (s : RecordSet) :=
  ∃ fs, matchesAll s.events s.rows fs ∧ result s.events fs 5 4 = (y .condition).1 ∧
    (y .notice).effective = false ∧
    exerciseDay (clause s.events fs 4 5) (BookOmission.agreement secondBill returned.clause)
      (BookOmission.notice secondBill returned.clause) 5 = .ok none

def agreesAtFive (s : RecordSet) := check s.events (⟨5,4,.failed⟩ :: s.rows) = true

theorem compare_iff (h : Block.solved T BookReadings.sarbash J (exchangeSource returned) y)
    (s : RecordSet) : compare y s ↔ agreesAtFive s := by
  obtain ⟨_,_,u,v,_⟩ := restored_later y h
  unfold compare agreesAtFive
  rw [check_iff,u,v]
  constructor
  · rintro ⟨fs,m,e,_⟩
    refine ⟨fs,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|a
    · exact e
    exact m _ a
  rintro ⟨fs,m⟩
  have failed : (clause s.events fs 4 5).status 5 = .failed :=
    m ⟨5,4,.failed⟩ (by simp)
  exact ⟨fs,fun r h => m r (List.mem_cons.mpr (.inr h)),failed,rfl,
    by simp [exerciseDay,failed,bind,Except.bind,pure,Except.pure]⟩

end Obligations.Audit.BookTrigger
