import Audit.AssessmentDomain
import Audit.PostingStatementTests

namespace Obligations.Audit.AssessmentDomainTests
open PostingStatementTests AssessmentDomain AssignedSetoff Setoff

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def notice := limited input.history.notice ⟨0,300⟩ ⟨200,700⟩
def stage : Stage String := ⟨notice,some true,⟨3,0⟩,⟨4,0⟩,⟨0,300⟩,⟨200,700⟩⟩

noncomputable def base :=
  (sourceBook (AssignedExecution.book input facts.d) [notice.id]).throughDate input.cut

noncomputable def start : Working base input.cut := ⟨⟨input.cut,base,[]⟩,.initial,rfl,rfl⟩

private def get {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def last := get (stage.post start input.cut) rfl
noncomputable def result : Setoff.Result String := {last.toResult with entries := last.entries.reverse}

theorem steps : PostingPlan.plan (AssignedExecution.book input facts.d) notice "Ф" input.cut result := by
  refine ⟨[stage],rfl,last,?_,rfl⟩
  change PostedInSequence input.cut [stage] start last
  rw [PostedInSequence]
  refine ⟨last,rfl,?_,rfl⟩
  intro t m
  cases m

theorem support : supports input result := by
  refine Or.inr ⟨facts,?_⟩
  change BoundaryPlan.both facts input.history.notice result
  refine ⟨⟨300,?_,?_⟩,fun diff => False.elim (diff rfl)⟩
  · exact ⟨[⟨⟨3,0⟩,300⟩],rfl,rfl⟩
  · exact steps

theorem amount : result.applied input.history.notice.id = 300 := by rfl

theorem common : ∃ r report, AssignedExecution.shared input r ∧ r.ledger = result ∧
    AssignedSlices.read input r = .ok report ∧ CoveredStatement.report input r = some report ∧
    AssignedCoverage.priceRead input r = .ok 350 ∧ CoveredStatement.exact r report := by
  obtain ⟨_,r,report,shared,eq,h,same,_,parts⟩ := (statement input result).mp support
  refine ⟨r,report,shared,eq,h,same,?_,parts⟩
  unfold AssignedCoverage.priceRead
  rw [eq]
  rfl

theorem reject : ¬ supports input {result with entries := []} := by
  intro empty
  have eq := unique input result _ support empty
  have diff := congrArg (fun x => x.applied input.history.notice.id) eq
  change 300 = 0 at diff
  contradiction

def misdirected := {input with history := {input.history with
  notice := {input.history.notice with recipient := "Т"}}}

noncomputable def restored := PostingReady.initialLedger (AssignedExecution.book input facts.d)
  misdirected.history.notice input.cut

theorem former : supports misdirected restored := by
  refine Or.inl ⟨facts.date,facts.ok,facts.s,_,facts.d,facts.state,facts.snap,?_,rfl⟩
  apply Or.inr
  apply Or.inl
  change ("Т" : String) ≠ "Ф"
  decide

theorem preserved : ∃ r, AssignedExecution.shared misdirected r ∧ r.ledger.entries = [] ∧
    AssignedCoverage.priceRead misdirected r = .ok 650 := by
  obtain ⟨_,r,_,valid,eq,_⟩ := (statement misdirected restored).mp former
  refine ⟨r,valid,?_,?_⟩
  · rw [eq]; rfl
  · unfold AssignedCoverage.priceRead
    rw [eq]
    rfl

end Obligations.Audit.AssessmentDomainTests
