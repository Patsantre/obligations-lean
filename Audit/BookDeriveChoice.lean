import Audit.BookDeriveFacts
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open ChoiceConsistency ChoiceOfPerformance ProperPerformanceConsistency
def authority (d : Declaration P) : Prop :=
  d.agreement.available d.selected ∧ match d.stage with
    | .awaitingChoice => d.actor = .choiceBy d.agreement.holder
    | .deadlineMissed => d.actor = remedyForMissedChoice d.agreement.holder
    | .fixed _ => False

def retained : ChoiceStage P → Option P
  | .fixed p => some p
  | _ => none

def authorityTest (d : Declaration P) (f : available d) : Decidable (authority d) := by
  letI : Decidable (d.agreement.available d.selected) := f
  unfold authority
  split <;> infer_instance

def choose : Program ⟨.notion,3⟩ := by
  rintro ⟨P,_⟩ a f
  letI := authorityTest a.history f
  refine ⟨some (if authority a.history then some a.history.selected else retained a.history.stage),fun valid => ?_⟩
  obtain ⟨y,w⟩ := alternative_realizable P a valid
  refine ⟨y,congrArg some ?_,w⟩
  split <;> rename_i d <;> rcases w.1 with ⟨p,e⟩|⟨p,e⟩
  · exact e.symm
  · exact (p d).elim
  · exact (d p).elim
  · rw [e]; cases a.history.stage <;> rfl

def verdict (h : ProperPerformanceConsistency.History I R T) (f : StandardsFacts h) : Verdict :=
  letI := f.meets
  letI := f.covered
  if h.standards.Proper h.tender then
    if Covered h.standards then .proper else .undetermined
  else .improper

def standards : Program ⟨.performance,0⟩ := by
  rintro ⟨I,R,T,_⟩ a f
  refine ⟨some (verdict a.history f),fun valid => ?_⟩
  obtain ⟨y,w⟩ := performance_realizable a valid
  refine ⟨y,congrArg some ?_,w⟩
  unfold verdict
  split
  · rename_i ok
    split
    · rename_i full
      exact (w.2 .proper () .proper ⟨rfl,full,ok⟩).symm
    · rename_i gap
      exact (w.2 .undetermined () .undetermined ⟨rfl,gap,ok⟩).symm
  · rename_i bad
    apply Eq.symm
    apply w.2 .improper () .improper
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro absent
    exact bad fun i r g => Classical.byContradiction fun n => absent ⟨i,r,g,n⟩

end Obligations.Audit.BookDerive
