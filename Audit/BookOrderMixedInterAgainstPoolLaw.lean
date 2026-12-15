import Audit.BookOrderMixedInterAgainstPoolBoundary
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
open AssignedSetoff (Reading EarlyScope Lawful)
open Subsidiary (Portion)
abbrev Rows (P : Type) := List (Discharge.Record String P)
abbrev Target (P : Type) := Discharge.Target String P

theorem clean (b : Ledger P) : (sourceBook b []).records = b.records := by
  change b.records.filter _ = b.records
  generalize b.records = rows
  induction rows with
  | nil => rfl
  | cons x xs ih => cases g : x.ground <;> simp [List.filter,g] at ih ⊢ <;> exact ih

variable (b : Ledger P) (n : Setoff.Notice P) (t : Moment)
theorem idleLaw : Lawful b n t (PostingReady.initialLedger b n t) := by
  refine ⟨fun _ => rfl,?_⟩
  change PairedRecords (sourceBook b [n.id]).records (sourceBook (sourceBook b [n.id]) []).records []
  rw [clean]; exact .initial

structure Params (P : Type) where
  holder : P
  asked : Portion
  assigned : Portion
  counter : Discharge.Duty String P
  basis : Moment
  dates : Dates

variable (mode : Reading) (early : EarlyScope) (p : Params P)
def trial := PostingReady.trials b p.holder n p.asked p.assigned mode p.counter p.basis t
def assess := selectTrial (trial b n t mode p) p.dates n early

theorem lawful (l : Setoff.Result P) (run : assess b n t mode early p = .ok l) :
    Lawful b n t l := by
  have ok := (selected _ _ _ _ _).mp run
  rcases fromTrial _ _ _ _ _ ok with h|h
  · exact AssignedSetoff.boundary_bar b p.holder _ p.asked p.assigned mode n p.counter
      p.basis t p.dates.certain (idleLaw b n t) l h
  exact AssignedSetoff.boundary_bar b p.holder _ p.asked p.assigned mode
    {n with activeEarlyByLaw := none} p.counter p.basis t p.dates.certain (idleLaw b n t) l h

theorem pair (l : Setoff.Result P) (fresh : (sourceBook b [n.id]).records = b.records)
    (ok : Lawful b n t l) : PairedRecords b.records l.book.records l.entries.reverse := by
  rw [← fresh]
  exact ok.2
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
