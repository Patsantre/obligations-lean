import Audit.BookOrderMixedInterAgainstPoolLiveRun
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
namespace Live
open Subsidiary (Portion)
variable {b : Batch P} {mode : AssignedSetoff.Reading} {c : Clock}
    {w : Carry P} {qs : List (Request P)} {z : Report P}

def sum (k : Key P) (z : Report P) := BatchPayments.sum (debit k) z.lines

theorem roll (h : HistoryTrace b mode c w qs z) (k : Key P) :
    total k z.final.core.journal = total k w.core.journal + sum k z := by
  induction h with
  | nil => simp [sum,BatchPayments.sum]
  | @step w q qs p l last ls _ _ ok _ ih =>
    simp only [sum] at ih
    simp only [sum,BatchPayments.sum,debit]
    rw [ih]
    simp only [push,Pool.push,plus,count p.plan k l.entries ok.2.2.1 0,Nat.sub_zero,used,Setoff.Result.applied]
    omega

theorem bookBalance (h : explains b mode c z) (k : Key P) :
    total k z.final.core.journal = sum k z := by
  rw [roll h.2.2.1]
  exact Nat.zero_add _

theorem chained {rows : Rows P} (h : HistoryTrace b mode c w qs z)
    (prior : PairedRecords rows w.core.rows w.core.entries) :
    PairedRecords rows z.final.core.rows z.final.core.entries := by
  induction h with
  | nil => exact prior
  | step _ run ok _ ih => exact ih (pairedAppend prior (pair _ _ _ _ ok.1 (certified _ _ _ run)))

theorem pairs (h : explains b mode c z) :
    PairedRecords (baseBook b).records z.final.core.rows z.final.core.entries :=
  chained h.2.2.1 .initial

def conserved (z : Report P) (k : Key P) (face : Nat) :=
  sum k z ≤ face ∧ ∀ u, CoverageMultiplicity.hits (portions k z.final.core.journal) u ≤ 1

theorem limits (h : explains b mode c z) (q : Request P) (m : q ∈ b.requests) :
    (∃ d, (baseBook b).findDuty q.notice.active.target = .ok d ∧
      conserved z q.notice.active.target d.case.schedule.units) ∧
    conserved z q.notice.passive.target (file b q).claim.quantity := by
  have limits' (k : Key P) (n : Nat) (ok : safe k n z.final.core.journal = true) : conserved z k n := by
    have v := (safe_exact ..).mp ok
    exact ⟨(bookBalance h k) ▸ capacity k n _ v,once k n _ v⟩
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

end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
