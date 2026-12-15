import Audit.BookBankCharge
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (l : Ledger P)

open IndependentGuaranteeConsistency
variable (candidate : P)

def stateCase : Assessment (Variation.State String P) Unit :=
  ⟨{initial := terms l},cut l,cut l,()⟩

def approach : Moment := ⟨(sent l).day,0⟩

def assignmentCase : Assessment (Assignment.File String P) AssignmentClause :=
  let deal : Cession.Deal String P :=
    {id := "предложение",instrument := l.contract.id,fromParty := l.beneficiary,
     toParty := candidate,conditionalOnPermission := true}
  ⟨⟨terms l,deal,{completeThrough := some (approach l)},l.beneficiary⟩,
   approach l,cut l,(terms l).assignment⟩

def dispatched :=
  (dispatch l).release l.contract.id ⟨l.contract.bank,l.beneficiary,l.principal⟩ (.endOfDay (cut l).day)

def review := Examination.schedule (file l true) l.contract.request (cut l)

def evidence :=
  dispatched l = .ok (some (issue l)) ∧
  (file l true).stateAt (cut l) = .ok (stateCase l).history ∧
  Assignment.model.admissible (assignmentCase l candidate) ∧
  GuaranteePacketConsistency.model.admissible (packetCase l)

def events :=
  Witness GuaranteeReleaseConsistency.model (releaseCase l) (some (issue l)) ∧
  Witness revisionModel (stateCase l) (some (terms l),some (terms l)) ∧
  (∃ o, Witness Assignment.model (assignmentCase l candidate) o ∧ o ≠ .ok .transferred) ∧
  Witness GuaranteePacketConsistency.model (packetCase l)
    (.ok (.complete (sent l) (arrived l)),review l)

theorem events_read (ok : evidence l candidate) : events l candidate := by
  obtain ⟨released,_,legal,valid⟩ := ok
  obtain ⟨t,wt⟩ := GuaranteeReleaseConsistency.dispatch_realizable (releaseCase l) rfl
  have ht : t = some (issue l) := wt.2 () () (.recorded _) released
  obtain ⟨v,wv⟩ := revision_realizable (stateCase l)
    (by change (cut l).before (cut l) = false; simp [Moment.before])
  have hv : v = (some (terms l),some (terms l)) := Prod.ext wv.1.1 wv.1.2
  obtain ⟨o,wo⟩ := Assignment.assignment_realizable (assignmentCase l candidate) legal
  obtain ⟨b,wb⟩ := GuaranteePacketConsistency.packet_realizable (packetCase l) valid
  have pass : (terms l).presentation.withinDeadline (deadline l) (sent l) = true := by
    simp [Presentation.Policy.withinDeadline,terms,deadline,sent]
    omega
  have result := (GuaranteePacketConsistency.packet_result _ _ valid).1
  have hb : b = (.ok (.complete (sent l) (arrived l)),review l) := by
    apply Prod.ext
    · have eq := wb.2 () () (.presentation _) result
      change b.1 = .ok (if (terms l).presentation.withinDeadline (deadline l) (sent l)
        then .complete (sent l) (arrived l) else .outsidePeriod) at eq
      rw [pass] at eq
      exact eq
    · exact wb.2 () () (.review _) rfl
  rw [ht] at wt
  rw [hv] at wv
  rw [hb] at wb
  refine ⟨wt,wv,⟨o,wo,?_⟩,wb⟩
  intro transferred
  rcases (wo.1.mp transferred).2 with without | ⟨withConsent,_⟩ <;> contradiction

end Obligations.Audit.BookBank
