import Audit.BookFillWork
namespace Obligations.Audit.BookWork
open Consistency Composition Damages PerformanceAfterLiability
open AtDebtorExpense (Replacement)
variable {P : Type} [DecidableEq P]
variable (file : BookElection.File P) (contract : String) (h : BookElection.Hearing file)
variable (i : Incident file)


theorem retain_valid (later : file.requested < h.day)
    (same : (result file contract i).claim = ref file contract) :
    (CompensatedPerformanceConsistency.model String P BookElection.Act).admissible
      (caseAt file contract h i) := by
  have valid : (CompensatedPerformanceConsistency.model String P BookElection.Act).admissible
      (caseAt file contract h i) := by
    refine ⟨?_,?_,rfl,⟨rfl,?_,?_,?_⟩,?_,rfl,rfl,rfl,rfl,?_,?_⟩
    all_goals simp [caseAt,matter,episode,breach,same,ref,beforeHearing,moment,
      evidence,ClaimTransfer.Statutory.Evidence.atTime,Surety.Moment.before,
      BookElection.hearing,BookElection.original,ChoiceSettlement.AlternativeDuty.fixedDuty] <;> try omega
  exact valid

variable (q : Quote file)
theorem expense_valid (later : file.requested < h.day)
    (same : (result file contract i).claim = ref file contract)
    (liable : liability file contract i = .liable) :
    (ReplacementWorkConsistency.model String P).admissible
      ⟨order file contract h i q,beforeHearing file h,beforeHearing file h,()⟩ := by
  let x := order file contract h i q
  have valid : x.supported := by
    refine ⟨rfl,?_,?_,?_,Nat.zero_lt_one,?_,?_,?_⟩
    all_goals simp [x,order,breach,same,ref,moment,beforeHearing,Surety.Moment.before,
      q.independent.1,q.independent.2,q.within,Breach.liability,liable] <;> try omega
  have clock : x.ordered.before x.ordered = false := by simp [Surety.Moment.before]
  exact ⟨valid,rfl,clock⟩

open Cover
theorem cover_valid (spot : Nat) (later : file.requested < h.day)
    (same : (result file contract i).claim = ref file contract)
    (liable : liability file contract i = .liable) (useDeal : Bool) :
    (CoverPriceConsistency.model String P).admissible
      (coverAt file contract h i q spot useDeal) := by
  have valid (d : Bool) : (CoverPriceConsistency.model String P).admissible
      (coverAt file contract h i q spot d) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,Nat.zero_lt_one⟩
    all_goals simp [coverAt,order,breach,same,ref,moment,beforeHearing,Surety.Moment.before,
      q.independent.1,q.independent.2,Breach.liability,liable] <;> try omega
    cases d <;> decide
  exact valid useDeal
end Obligations.Audit.BookWork

namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]
variable (job : WorkCase P) (t : BookReadings.Terms) (r : Profile)
local notation "F" => job.file
local notation "C" => job.contract
local notation "H" => job.hearing
local notation "I" => job.incident
local notation "Q" => job.quote
local notation "J" => workBlock P
local notation "S" => workSource job

theorem work_valid (ok : WorkOK job) : Block.valid t r J S := by
  have self (m : Moment) : m.before m = false := by simp [Moment.before]
  intro k
  cases k
  · exact self _
  · exact self _
  · exact ⟨self _,ok.hearingDay⟩
  · exact ok.paid.1
  · exact BookWork.cover_valid F C H I Q job.spot ok.delay.1 ok.same ok.liable _
  · exact BookWork.retain_valid F C H I ok.delay.1 ok.same
  · exact BookWork.expense_valid F C H I Q ok.delay.1 ok.same ok.liable
  · exact ok.paid.2.1
  · exact ⟨rfl,rfl⟩
  · exact ok.possible

end Obligations.Audit.BookFill
