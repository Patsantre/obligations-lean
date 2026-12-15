import Audit.BookSetoffProofExecution
import Audit.AssignedPosting
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

open Consistency Composition AssignedBar
open ClaimTransfer.Statutory (Evidence)
variable {I : Type} [DecidableEq I]
variable (a : Input P I) (o : Result P)

theorem stable (e : Evidence) (cut seen : Moment) (h : cut.before seen = true ∨ seen = cut)
    (v : Bool) (old : e.atTime cut = some v) : e.atTime seen = some v := by
  cases e with
  | pending => contradiction
  | decided b t =>
    simp [Evidence.atTime] at old ⊢
    rcases h with lt|rfl
    · split at old
      · contradiction
      split
      · simp [Moment.before] at *
        omega
      exact old
    exact old

def reviewDate := a.history.notice.delivered = some a.cut ∧ a.knownThrough.before a.cut = false

theorem visible (date : reviewDate a) (run : produced a o) (posted : o.ledger.entries ≠ []) :
    a.history.notice.active.limitationExpired.atTime a.knownThrough = some false ∧
    a.history.notice.deliveryProved.atTime a.knownThrough = some true ∧
    a.history.notice.validDeclaration.atTime a.knownThrough = some true := by
  obtain ⟨cut,hit,no,del,valid⟩ := documented a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run posted
  have eq := Option.some.inj (hit.symm.trans date.1)
  subst cut
  have le : a.cut.before a.knownThrough = true ∨ a.knownThrough = a.cut := by
    have h := date.2
    cases ha : a.cut
    cases hb : a.knownThrough
    simp [ha,hb,Moment.before] at *
    omega
  exact ⟨stable _ _ _ le _ no,stable _ _ _ le _ del,stable _ _ _ le _ valid⟩

theorem clean (date : reviewDate a) (run : produced a o)
    (unresolved : a.history.notice.active.limitationExpired.atTime a.knownThrough ≠ some false) :
    o.ledger.entries = [] ∧ o.ledger.book.records = prior a.history ∧
      o.applied = 0 ∧ o.holderRemaining = o.holderBefore := by
  have nil : o.ledger.entries = [] := by
    by_cases h : o.ledger.entries = []
    · exact h
    exact False.elim (unresolved (visible a o date run h).1)
  obtain ⟨extra,rows,len⟩ := records a o run
  cases extra with
  | nil => exact ⟨nil,rows,by simp [Result.applied,Setoff.Result.applied,nil],
      by simp [Result.holderRemaining,Result.applied,Setoff.Result.applied,nil]⟩
  | cons => simp [nil] at len

theorem reviewed (date : reviewDate a) :
    Witness (AssignedBar.model P I) a o ↔ produced a o := by
  rw [AssignedBar.model,ParagraphSources.Applications.witness_iff,Family.witness_iff]
  refine ⟨And.left,fun run => ⟨run,?_⟩⟩
  intro i active
  cases i with
  | posting b cut =>
    obtain ⟨rfl,rfl,expired⟩ := (show b = a.history.other ∧ cut = a.knownThrough ∧
      a.history.notice.active.limitationExpired.atTime a.knownThrough = some true from active)
    apply (AssignedPosting.refused_iff a o a.history.other run rfl
      (Setoff.activeLimitationBars _ _ expired)).mpr
    simp [Setoff.Result.applied,(clean a o date run (by simp [expired])).1]
  | bar =>
    have expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true := active
    obtain ⟨rows,w⟩ := SetoffAmountConsistency.barred_realizable
      (⟨(a.history.other,a.history.notice),a.cut,a.knownThrough,()⟩ : Assessment _ Unit) active
    have same : rows = o.ledger.entries :=
      (show rows = [] from w.1).trans (clean a o date run (by simp [expired])).1.symm
    subst rows
    exact w
  | amount r =>
    have other : produced a r := active
    have eq := Option.some.inj (Except.ok.inj (other.symm.trans run))
    subst r
    obtain ⟨⟨amt,left⟩,w⟩ := SetoffAmountConsistency.assignment_realizable
      (⟨o,a.cut,a.knownThrough,()⟩ : Assessment _ Unit) trivial
    have amount : amt = o.applied := w.1.1
    have rest : left = o.holderRemaining := (w.2 () () (.leftWithHolder _) rfl).symm
    subst amt left
    exact w
end Obligations.Audit.BookSetoffProof
