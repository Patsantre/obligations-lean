import Audit.CourtAwardRange

namespace Obligations.Audit.CourtAwardEvidence
open Consistency CourtOffsetConsistency PenaltyConsistency

private def confirm [DecidableEq V] (found : Except E V) (expected : V) (mismatch : E) : Except E Unit :=
  match found with
  | .error e => .error e
  | .ok value => if value = expected then .ok () else .error mismatch

private theorem confirm_exact [DecidableEq V] (found : Except E V) (expected : V) (mismatch : E) :
    confirm found expected mismatch = .ok () ↔ found = .ok expected := by
  cases found with
  | error => simp [confirm]
  | ok v => by_cases same : v = expected <;> simp [confirm,same]

private theorem checks_exact (x y : Except E Unit) :
    (x >>= fun _ => y) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x <;> simp [bind,Except.bind]

deriving instance DecidableEq for Damages.Loss

variable [DecidableEq K] [DecidableEq P]

def checkRecords (ledger : OffsetDamagesConsistency.History K P) (cut known : Surety.Moment) :
    Except (Damages.Issue K) Unit :=
  let f := ledger.file
  if f.completeThrough.before cut then .error .incomplete
  else if !(f.limit matches .full) || f.limitTerms.isSome then .error .scope
  else do
    let mismatch := Damages.Issue.conflictingEntry f.ref.episode
    confirm (f.entries cut known (fun c => c matches .restored _)) ledger.restored mismatch
    confirm (f.entries cut known (· == .paidPenalty)) ledger.penalties mismatch
    confirm (f.entries cut known (· == .paidDamages)) ledger.damages mismatch
    confirm (f.assessLoss ledger.restored cut known) ledger.loss mismatch

theorem records_exact (a : Assessment CourtHistory Penalty.MinimumUnitReading)
    (ledger : OffsetDamagesConsistency.History K P) :
    checkRecords ledger a.cut a.knownThrough = .ok () ↔
      ledger.file.completeThrough.before a.cut = false ∧
      (OffsetDamagesConsistency.model K P).admissible (settlement a ledger 0) := by
  change _ ↔ _ ∧ ledger.file.limit = .full ∧ ledger.file.limitTerms = none ∧ _ ∧ _ ∧ _ ∧ _
  cases complete : ledger.file.completeThrough.before a.cut <;> cases limit : ledger.file.limit <;>
    cases terms : ledger.file.limitTerms <;>
    simp [checkRecords,complete,limit,terms,checks_exact,confirm_exact]
  rfl

def checkFacts (h : Hearing K P) (terms : TariffFile K P) : Except (Damages.Issue K) Unit :=
  let a := h.assessment
  if a.knownThrough.before a.cut || a.knownThrough.before h.ref.occurred then .error .chronology
  else if (terms.incident.breachOn h.ref.occurred.day).isNone ||
      terms.incident.responsibleOn h.ref.occurred.day != .liable then .error .liabilityEvidence
  else if a.history.findings.review a.history.accrued.origin != .mayReduce then .error .penaltyEvidence
  else .ok ()

theorem facts_exact (h : Hearing K P) (terms : TariffFile K P) :
    checkFacts h terms = .ok () ↔
      PenaltyConsistency.model.admissible (h.tariffAssessment terms) ∧ court.admissible h.assessment := by
  change _ ↔ (_ ∧ (∃ base, terms.incident.breachOn h.ref.occurred.day = some base) ∧
    terms.incident.responsibleOn h.ref.occurred.day = .liable) ∧ _ ∧ _
  unfold checkFacts
  cases found : terms.incident.breachOn h.ref.occurred.day <;>
    simp [Hearing.tariffAssessment,found,Option.isNone] <;> repeat' split <;> simp_all
  intros
  simp_all

def checkedRange (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P) : Except (Damages.Issue K) CourtAwardRange.Awards := do
  let range ← CourtAwardRange.available h terms ledger.file
  checkFacts h terms
  checkRecords ledger h.assessment.cut h.assessment.knownThrough
  return range

theorem checkedRange_exact (h : Hearing K P) (terms : TariffFile K P)
    (ledger : OffsetDamagesConsistency.History K P) (range : CourtAwardRange.Awards) :
    checkedRange h terms ledger = .ok range ↔ CourtAwardRange.available h terms ledger.file = .ok range ∧
      (PenaltyConsistency.model.admissible (h.tariffAssessment terms) ∧ court.admissible h.assessment) ∧
      ledger.file.completeThrough.before h.assessment.cut = false ∧
      (OffsetDamagesConsistency.model K P).admissible (settlement h.assessment ledger 0) := by
  rw [← facts_exact,← records_exact]
  cases a : CourtAwardRange.available h terms ledger.file <;>
    cases b : checkFacts h terms <;> cases c : checkRecords ledger h.assessment.cut h.assessment.knownThrough <;>
    simp [checkedRange,a,b,c,bind,Except.bind,pure,Except.pure]

end Obligations.Audit.CourtAwardEvidence
