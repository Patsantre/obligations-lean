import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewAudit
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
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
namespace Review
variable (f : CaseFile P) (mode : AssignedSetoff.Reading) (b : Basis) (xs : List (Item P))

def outcome : Except Issue (Result P) → Option Issue
  | .error e => some e
  | .ok _ => none

def status (want : Option Issue) : Constraint := sparse {
  reads := (comparisons (events f.base.docket.batch) ++ comparisons (Dated.keys f)) ++ comparisons (keys f xs)
  run := fun r => decide (outcome (evaluate f mode b xs r) = want)
  stable := by
    intro a d same
    have old := localClock (events f.base.docket.batch) a d (fun e k =>
      same e (List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ k)))
    have eq (e) (k : e ∈ comparisons (Dated.keys f)) := same e
      (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ k))
    have full := localClock (Dated.keys f) a d eq
    have last := localClock (keys f xs) a d (fun e k => same e (List.mem_append_of_mem_right _ k))
    have sub (w : Journal P) : settle f mode w a = settle f mode w d := by
      have j := localClock (Flow.keys (filtered f w)) a d (fun e k => eq e (subreads f w e k))
      have t : stamp (events (filtered f w).docket.batch) a =
          stamp (events (filtered f w).docket.batch) d := old
      simp only [settle,Title.solve,j,t]
    simp only [evaluate,diagnose,last,full,sub] }

theorem status_exact (want : Option Issue) {r : Relation} (hr : chronological r) :
    (status f mode b xs want).run r = true ↔ outcome (evaluate f mode b xs r) = want := by
  rw [status,sparse_exact _ hr]
  exact decide_eq_true_iff _

theorem notice_only (u : Report P) (c : Clock) (id : String) :
    outcome (finish f b xs c u) ≠ some (.notice id) := by
  have opening (ps : List (Posting P)) : allocate b ps ≠ .error (.notice id) := by
    induction ps with
    | nil => intro e; cases e
    | cons p ps ih =>
      rw [allocate]
      cases e : assess b p with
      | error err =>
        intro h
        cases h
        unfold assess at e
        split at e
        · contradiction
        split at e
        · cases e
        split at e <;> cases e
      | ok n =>
        cases g : allocate b ps with
        | error err => intro h; cases h; exact ih g
        | ok => intro h; cases h
  have replay (ys : List (Item P)) (w : Account P) : run c u w ys ≠ .error (.notice id) := by
    induction ys generalizing w with
    | nil => intro e; cases e
    | cons y ys ih =>
      cases t : step c u w y <;> simp [run,t,ih]
  unfold finish
  split
  · split
    · rename_i e g
      intro h; cases h; exact opening _ g
    split
    · rename_i e g
      intro h; cases h; exact replay _ _ g
    intro h; cases h
  intro h; cases h
theorem notice_origin (r : Relation) (id : String)
    (h : outcome (evaluate f mode b xs r) = some (.notice id)) :
    diagnose f mode r = .error (.notice id) := by
  cases t : diagnose f mode r with
  | error e => simp [evaluate,t,outcome] at h; rw [h]
  | ok u =>
    simp only [evaluate,t] at h
    exact False.elim (notice_only f b xs u _ id h)
end Review
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
