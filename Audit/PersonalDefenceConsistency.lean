import Obligations.SeveralDebtors
import Obligations.Consistency

namespace Obligations.Audit.PersonalDefenceConsistency
open Consistency SeveralDebtors

structure History (Party Act : Type) where
  creditor : Party
  duties : Party → Content Act
  facts : Party → ClaimFacts
  affected : Party
  event : PersonalEvent

structure Claim (Party Act : Type) where
  claimant : Party
  respondent : Party
  requested : Content Act

inductive Rule where | claimAgainstDebtor | otherDebtor

private def claimMatches (h : History Party Act) (q : Claim Party Act) :=
  (Obligation.mk q.respondent h.creditor (h.duties q.respondent)).MatchesClaim
    q.claimant q.respondent q.requested

/-- Один исход задаёт пройденные проверки по всем адресатам. Событие уже
квалифицировано как личное возражение одного должника на дату среза. -/
def model (Party Act : Type) [DecidableEq Party] :
    Model (History Party Act) Unit Rule (Claim Party Act) Bool (Claim Party Act → Prop) where
  admissible a := a.knownThrough.before a.cut = false
  possible a result := ∀ q, result q ↔ claimMatches a.history q ∧
    (if q.respondent = a.history.affected then
      a.history.event.apply (a.history.facts q.respondent) else a.history.facts q.respondent).PassesTwoChecks
  derives a rule q answer :=
    let h := a.history
    match rule with
    | .claimAgainstDebtor => (answer = true ↔ claimMatches h q ∧
        (record h.facts h.affected h.event q.respondent).PassesTwoChecks)
    | .otherDebtor => q.respondent ≠ h.affected ∧
        (answer = true ↔ claimMatches h q ∧ (h.facts q.respondent).PassesTwoChecks)
  satisfies result q answer := answer = true ↔ result q
  gap _ _ := False

theorem personalDefence_realizable (Party Act : Type) [DecidableEq Party] :
    JointlyRealizable (model Party Act) := by
  intro a _
  let h := a.history
  refine ⟨fun q => claimMatches h q ∧ (record h.facts h.affected h.event q.respondent).PassesTwoChecks,
    fun _ => Iff.rfl, ?_⟩
  intro rule q answer finding
  cases rule with
  | claimAgainstDebtor => exact finding
  | otherDebtor =>
    obtain ⟨different, answerForOther⟩ := finding
    change answer = true ↔ claimMatches h q ∧ (record h.facts h.affected h.event q.respondent).PassesTwoChecks
    rw [otherDebtorUnchanged _ _ _ different]
    exact answerForOther

theorem personalDefence_compatible (Party Act : Type) [DecidableEq Party] :
    Compatible (model Party Act) := joint_implies_compatible _ (personalDefence_realizable Party Act)
end Obligations.Audit.PersonalDefenceConsistency
