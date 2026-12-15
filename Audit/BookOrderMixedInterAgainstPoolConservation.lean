import Audit.BookOrderMixedInterAgainstPoolRun
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
variable {b : Batch P} {mode : AssignedSetoff.Reading} {c : Clock}
    {w : State P} {qs : List (Request P)} {z : Report P}

variable {A : Type}
def debit (k : Key P) (x : LineData P A) :=
  (if active x.plan = k then used x.plan x.out else 0) +
  (if passive x.plan = k then used x.plan x.out else 0)

def sum (k : Key P) (z : ReportData P A) := BatchPayments.sum (debit k) z.lines

theorem roll (h : Trace b mode c w qs z) (k : Key P) :
    total k z.final.journal = total k w.journal + sum k z := by
  induction h with
  | nil => simp [sum,BatchPayments.sum]
  | @step w q qs p l last ls _ _ ok _ ih =>
    simp only [sum] at ih
    simp only [sum,BatchPayments.sum,debit]
    rw [ih,increment p w l ok]
    omega

theorem balanced (h : explains b mode c z) (k : Key P) :
    total k z.final.journal = sum k z := by
  rw [roll h.2.2.1]
  exact Nat.zero_add _

theorem chained {rows : Rows P} (h : Trace b mode c w qs z)
    (prior : PairedRecords rows w.rows w.entries) :
    PairedRecords rows z.final.rows z.final.entries := by
  induction h with
  | nil => exact prior
  | step _ run ok _ ih => exact ih (paired _ _ _ prior run ok)

theorem pairs (h : explains b mode c z) :
    PairedRecords (baseBook b).records z.final.rows z.final.entries :=
  chained h.2.2.1 .initial

def conserved (z : Report P) (k : Key P) (face : Nat) :=
  sum k z ≤ face ∧ ∀ u, CoverageMultiplicity.hits (portions k z.final.journal) u ≤ 1

theorem limits (h : explains b mode c z) (q : Request P) (m : q ∈ b.requests) :
    (∃ d, (baseBook b).findDuty q.notice.active.target = .ok d ∧
      conserved z q.notice.active.target d.case.schedule.units) ∧
    conserved z q.notice.passive.target (file b q).claim.quantity := by
  have limits' (k : Key P) (n : Nat) (ok : safe k n z.final.journal = true) : conserved z k n := by
    have v := (safe_exact ..).mp ok
    exact ⟨(balanced h k) ▸ capacity k n _ v,once k n _ v⟩
  have g := h.2.2.2 q m
  unfold guardKey face at g
  cases t : (baseBook b).findDuty q.notice.active.target with
  | error =>
    change (request b q mode c).history.other.findDuty (request b q mode c).history.notice.active.target = _ at t
    simp [t,Except.toOption] at g
  | ok d =>
    have e : (request b q mode c).history.other.findDuty (request b q mode c).history.notice.active.target =
        .ok d := t
    simp [e,Except.toOption] at g
    exact ⟨⟨d,rfl,limits' _ _ g.1⟩,limits' _ _ g.2⟩
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
