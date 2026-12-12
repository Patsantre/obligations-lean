import Obligations.AssumedPerformance
import Obligations.Consistency

namespace Obligations.Audit.DebtAssumptionConsistency
open DebtAssumption Consistency
open Surety (Moment)

structure History (K P : Type) where
  agreement : Agreement K P
  facts : Facts K P
  signed : Moment
  consent : Option Moment
  advance : Option (K × Moment) := none

variable [DecidableEq K] [DecidableEq P]

private def supported (h : History K P) (cut known : Moment) : Prop :=
  let a := h.agreement
  known.before cut = false ∧ h.facts.completeThrough.before known = false ∧
  a.ref.original ≠ a.ref.creditor ∧ a.ref.original ≠ a.ref.incoming ∧ a.ref.creditor ≠ a.ref.incoming ∧
  a.clause = .ordinary ∧ h.facts.form = none ∧ h.facts.assents = a.simultaneous h.signed ∧
  (∀ t, h.consent = some t → t.before h.signed = false) ∧
  match h.advance with
  | none => h.facts.advance = [] ∧ h.facts.messages = (h.consent.map a.directConsent).toList
  | some (id,granted) =>
    a.signers = .debtors ∧ granted.before h.signed = true ∧
    h.facts.advance = [⟨id,a.ref.contract,a.ref.debt,a.ref.creditor,a.ref.original,none,granted,none,true⟩] ∧
    h.facts.messages = (h.consent.map (fun date => Message.mk a.ref .completedTransfer a.ref.incoming
      a.ref.creditor date (.received date) date)).toList

private def schedule (h : History K P) (cut : Moment) :=
  let d := ordinaryOutcome h.agreement.signers h.agreement.business h.signed cut h.consent h.agreement.notBefore
  if h.advance.isSome && d.finding == .noConsent then {d with finding := .awaitingNotice} else d

private theorem agrees (h : History K P) (cut known : Moment) (valid : supported h cut known) :
    h.agreement.decide h.facts cut known = .ok (schedule h cut) := by
  obtain ⟨clock,full,oc,oi,ci,clause,form,entries,sequence,details⟩ := valid
  cases route : h.advance with
  | none =>
    rw [route] at details
    simpa [schedule,route] using h.agreement.ordinary_decision _ _ _ _ _ clock full oc oi ci clause form
      details.1 details.2 entries sequence
  | some mandate =>
    obtain ⟨id,granted⟩ := mandate
    rw [route] at details
    obtain ⟨who,prior,advance,messages⟩ := details
    simpa [schedule,route,who] using h.agreement.advance_decision _ _ _ _ _ id granted who prior
      clock full oc oi ci clause form advance messages entries sequence

private def coherent (s : Signers) (cut : Moment) (d : Decision) : Prop :=
  (d.mode.owesIncoming = true ↔ d.finding = .transferred) ∧
  (d.mode.owesOriginal = true ↔ d.finding ≠ .transferred ∨ s = .creditorAndIncoming) ∧
  (d.finding = .transferred ↔ ∃ t, d.effective = some t ∧ cut.before t = false)

private theorem positions (s : Signers) (b : Business) (signed cut : Moment) (consent delay : Option Moment) :
    coherent s cut (ordinaryOutcome s b signed cut consent delay) := by
  cases s <;> cases consent <;>
    simp [ordinaryOutcome,Id.run,coherent,Mode.owesIncoming,Mode.owesOriginal] <;>
    repeat' first | split | apply And.intro | rfl | trivial | contradiction | simp_all

inductive Conclusion where
  | decision (v : Except Problem Decision)
  | original (v : Bool)
  | incoming (v : Bool)

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Unit Unit Conclusion Decision where
  admissible a := supported a.history a.cut a.knownThrough
  possible a d := d = schedule a.history a.cut ∧ coherent a.history.agreement.signers a.cut d
  derives a _ _ f := let h := a.history
    match f with
    | .decision v => v = h.agreement.decide h.facts a.cut a.knownThrough
    | .original v => (v = true ↔ (schedule h a.cut).finding ≠ .transferred ∨ h.agreement.signers = .creditorAndIncoming)
    | .incoming v => (v = true ↔ (schedule h a.cut).finding = .transferred)
  satisfies d _ f := match f with
    | .decision v => v = .ok d
    | .original v => v = d.mode.owesOriginal
    | .incoming v => v = d.mode.owesIncoming
  gap _ _ := False

theorem transfer_realizable : JointlyRealizable (model K P) := by
  intro a valid
  let h := a.history
  have roles : coherent h.agreement.signers a.cut (schedule h a.cut) := by
    have base := positions h.agreement.signers h.agreement.business h.signed a.cut h.consent h.agreement.notBefore
    simp only [schedule]
    split
    · rename_i changed
      simp only [Bool.and_eq_true,beq_iff_eq] at changed
      simpa [coherent,changed.2] using base
    · exact base
  refine ⟨schedule h a.cut,⟨rfl,roles⟩,?_⟩
  intro _ _ f rule
  cases f with
  | decision _ => exact rule.trans (agrees h _ _ valid)
  | original _ => exact Bool.eq_iff_iff.mpr (rule.trans roles.2.1.symm)
  | incoming _ => exact Bool.eq_iff_iff.mpr (rule.trans roles.1.symm)

theorem transfer_compatible : Compatible (model K P) := joint_implies_compatible _ transfer_realizable

end Obligations.Audit.DebtAssumptionConsistency
