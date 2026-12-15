import Audit.DueAtNotice
import Audit.PostingPlan
import Audit.PostingLimit

namespace Obligations.Audit.BoundaryPlan
open AssignedSetoff PostingReady PostingStatement AssignedExecution
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable {a : AssignedBar.Input P I} (f : Facts a)

def assigned := AssignedSetoff.intersect f.g.part f.range

def allocation (n : Setoff.Notice P) (amount : Nat) (l : Setoff.Result P) : Prop :=
  let active := activePortion f.asked amount
  if active.hi == active.lo || (assigned f).hi == (assigned f).lo then
    initialLedger (book a f.d) a.history.notice a.cut = l
  else
    PostingPlan.plan (book a f.d) (limited n active (assigned f)) f.s.account.holder a.cut l

def atDate (n : Setoff.Notice P) (t : Option Moment) (l : Setoff.Result P) :=
  ∃ amount, DueAtNotice.amountIs a.reading.1 a.cut t n f.counter a.history.basis.arisen amount ∧
    allocation f n amount l

theorem date (n : Setoff.Notice P) (arrival : n.delivered = some a.cut) (t : Option Moment)
    (l : Setoff.Result P) :
    atDate f n t l ↔ PostingLimit.trial f n t = .ok l := by
  simp only [atDate,← DueAtNotice.computed,PostingLimit.trial,trials,postAtBoundary]
  cases eligible a.reading.1 n f.counter a.history.basis.arisen a.cut t with
  | error err => simp [bind,Except.bind]
  | ok amount =>
    have swap (p : Nat → Prop) : (∃ x, amount = x ∧ p x) ↔ p amount := by
      constructor
      · rintro ⟨_,rfl,h⟩; exact h
      exact fun h => ⟨_,rfl,h⟩
    simp only [Except.ok.injEq,swap,bind,Except.bind,allocation,assigned]
    split
    · simp [pure,Except.pure]
    · rw [← PostingPlan.posted _ (limited n _ _) _ _ arrival]
      exact (show ∀ x : Except (Damages.Issue String) (Setoff.Result P),
        x = .ok l ↔ x.mapError Issue.history = .ok l from
          fun x => by cases x <;> simp [Except.mapError]) _

def both (n : Setoff.Notice P) (l : Setoff.Result P) :=
  atDate f n f.dates.certain l ∧
    (f.dates.earliestPossible ≠ f.dates.certain →
      ∃ b, atDate f n f.dates.earliestPossible b ∧ b.entries = l.entries)

theorem dates (n : Setoff.Notice P) (arrival : n.delivered = some a.cut) (l : Setoff.Result P) :
    both f n l ↔ BoundaryAgreement.dated (PostingLimit.trial f) f.dates n l := by
  simp only [both,BoundaryAgreement.dated,date f n arrival]

def consistent (l : Setoff.Result P) : Prop :=
  let n := a.history.notice
  let ordinary := {n with activeEarlyByLaw := none}
  match n.activeEarlyByLaw, a.reading.2 with
  | none, _ | _, .includesAssignee => both f n l
  | _, .originalOnly => both f ordinary l
  | some _, .unresolved => both f n l ∧ ∃ b, both f ordinary b ∧ b.entries = l.entries

theorem agreement (l : Setoff.Result P) : consistent f l ↔ PostingLimit.agreed f l := by
  have full := dates f a.history.notice f.date.1
  have plain := dates f {a.history.notice with activeEarlyByLaw := none} f.date.1
  cases h : a.history.notice.activeEarlyByLaw <;> cases e : a.reading.2 <;>
    simp only [consistent,PostingLimit.agreed,BoundaryAgreement.ready,h,e,full,plain]

theorem statement (l : Setoff.Result P) : consistent f l ↔
    ∃ r report, shared a r ∧ r.ledger = l ∧
      AssignedSlices.read a r = .ok report ∧ CoveredStatement.report a r = some report ∧
      AssignedCoverage.priceRead a r = .ok (r.retained + r.holderRemaining) ∧ CoveredStatement.exact r report :=
  (agreement f l).trans (PostingLimit.statement f l)

end Obligations.Audit.BoundaryPlan
