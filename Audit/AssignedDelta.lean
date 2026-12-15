import Audit.JournalRecords

namespace Obligations.Audit.AssignedDelta
open AssignedExecution AssignedCoverage ConfirmedCoverage CoverageMultiplicity JournalDelta
open Discharge
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

structure Report where
  outOfRange : Nat
  repeats : Nat
  alreadyClosed : Nat
  notConfirmed : Nat
  outsideJournal : Nat
  recordsVerified : Bool
  deriving DecidableEq

def Report.uncredited (r : Report) :=
  r.outOfRange + r.repeats + r.alreadyClosed + r.notConfirmed

def entries := journal o.ledger o.notice.id

variable (d : Duty String P) (c : Delay.Case String P)

def report : Report :=
  let old := closed d.case a.cut a.cut
  let final := closed c a.cut a.knownThrough
  let ps := entries o
  ⟨beyond (face a) ps,excess (face a) ps,priorOverlap (face a) old ps,
   absent (face a) old final ps,other (face a) old final ps,
   JournalRecords.check o.ledger.book (target a) a.cut a.knownThrough o.notice.id ps⟩

theorem balance :
    AssignedGrowth.gain a d c + (report a o d c).uncredited =
      o.applied + (report a o d c).outsideJournal :=
  delta (face a) _ _ o.ledger o.notice.id

theorem duty (date : AssignedBar.delivered a) (valid : shared a o)
    (snap : restored a d) (hist : history a o = .ok c) :
    o.ledger.book.findDuty (target a) = .ok d := by
  obtain ⟨_,e,⟨g,h⟩,fr,_⟩ := valid
  obtain ⟨_,q⟩ := snap
  cases (Prod.mk.inj (Except.ok.inj (h.symm.trans q))).2
  obtain ⟨ends,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ h
  subst d
  let line := a.history.price.line a.cut ends
  have rows : o.ledger.book.duties = line :: (a.history.other.throughDate a.knownThrough).duties := by
    rw [fr.2,date.2]
    simp [book,Book.throughDate,line,ClaimTransfer.Denominated.line,Moment.before]
  unfold history Book.history at hist
  cases found : o.ledger.book.findDuty (target a) with
  | error => simp [found,bind,Except.bind] at hist
  | ok w =>
    have same := BookCoverage.head o.ledger.book line _ w rows found
    rw [← same]

theorem recorded (date : AssignedBar.delivered a) (valid : shared a o)
    (snap : restored a d) (hist : history a o = .ok c)
    (ok : (report a o d c).recordsVerified = true) :
    (report a o d c).uncredited = (report a o d c).repeats + (report a o d c).alreadyClosed := by
  have found := duty a o d c date valid snap hist
  have size : c.schedule.units = face a := by
    have frame := (o.ledger.book.history_preserves_facts _ _ _ _ _ found hist).2
    obtain ⟨_,h⟩ := snap
    obtain ⟨_,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ h
    rw [frame,eq]
    rfl
  have eq := JournalRecords.losses o.ledger.book (target a) a.cut a.knownThrough o.notice.id d c
    found hist (closed d.case a.cut a.cut) (entries o) ok
  rw [size] at eq
  exact eq

theorem reconcile (date : AssignedBar.delivered a) (valid : shared a o)
    (snap : restored a d) (hist : history a o = .ok c) (n : Nat) (read : priceRead a o = .ok n) :
    let r := report a o d c
    n + r.outsideJournal = o.retained + o.holderRemaining + r.uncredited ∧
    (n = o.retained + o.holderRemaining ↔ r.outsideJournal = r.uncredited) ∧
    (n < o.retained + o.holderRemaining ↔ r.uncredited < r.outsideJournal) ∧
    (o.retained + o.holderRemaining < n ↔ r.outsideJournal < r.uncredited) := by
  obtain ⟨e,⟨g,h⟩,sum,_⟩ := AssignedGrowth.reconcile a o date valid n read c hist
  obtain ⟨_,q⟩ := snap
  cases (Prod.mk.inj (Except.ok.inj (h.symm.trans q))).2
  have eq := balance a o d c
  have shares := AssignedSetoff.sharesAfterSetoff o
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

end Obligations.Audit.AssignedDelta
