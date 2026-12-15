import Audit.BookSubrogationTests
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def missing (n : ObjectionNotice) := n.outstanding n.lastOpportunity

/-- Only where no binding ruling controls, and no separate agreement displaces the rule. -/
def primary (n : ObjectionNotice) : ObjectionStatus :=
  if n.bindingRulingOnIssue then .priorRulingControls
  else if n.retainedByAgreement || !n.debtorInformed n.lastOpportunity ||
    n.lastOpportunity < n.objectionKnownFrom then .preserved
  else if (missing n).reportObjection || (missing n).provideEvidence
    then .cannotRaiseAgainstSurety else .preserved

def fork (n : ObjectionNotice) :=
  n.bindingRulingOnIssue = false ∧ n.retainedByAgreement = false ∧
  n.debtorInformed n.lastOpportunity = true ∧ n.objectionKnownFrom ≤ n.lastOpportunity ∧
  (missing n).reportObjection = false ∧ (missing n).provideEvidence = true ∧ n.response = .omitted

theorem difference (n : ObjectionNotice) : primary n ≠ n.status ↔ fork n := by
  unfold primary ObjectionNotice.status fork missing
  dsimp only
  split
  · simp_all
  split
  · simp_all; intro h i j; simp_all; omega
  split <;> split <;> simp_all <;> omega

def exampleNotice : ObjectionNotice where
  demandOn := 1
  lastOpportunity := 5
  ordered := by decide
  noticeToDebtor := .received 2
  objectionKnownFrom := 2
  reportedToSurety := .received 3
  evidenceAvailableOn := some 4
  response := .omitted

theorem evidence_gap :
    primary exampleNotice = .cannotRaiseAgainstSurety ∧
    exampleNotice.status = .preserved ∧
    primary {exampleNotice with evidenceSent := .received 5} = .preserved ∧
    primary {exampleNotice with evidenceSent := .received 6} = .cannotRaiseAgainstSurety ∧
    primary {exampleNotice with noticeToDebtor := .undelivered} = .preserved := by decide

end Obligations.Audit.BookWarning
