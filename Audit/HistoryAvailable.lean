import Audit.StageRead
import Audit.BookAvailable
import Audit.JournalExact

namespace Obligations.Audit.HistoryAvailable
open AssignedExecution AssignedCoverage Discharge
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)

theorem active (used : o.ledger.entries ≠ []) :
    StageRead.Readable a.cut (target a) o.ledger.book := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,snap,_⟩ := valid.2
  obtain ⟨_,xs,_,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid used d snap
  have cert := AssignedSetoff.assessed_targets a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  refine StageRead.replay _ _ _ _ xs _ ?_ replayed used
  intro s m
  obtain ⟨_,_,_,_,passive,_,dec,_⟩ := facts s m
  exact ⟨passive.trans cert.1,dec⟩

theorem idle (empty : o.ledger.entries = []) (d : Duty String P) (snap : restored a d) :
    history a o = .ok d.case := by
  have valid := (AssignedExecution.exact a o date).mpr run
  have found := JournalExact.find a o date valid d snap
  have no (r) (m : r ∈ o.ledger.book.records) (hit : r.target = target a) : False := by
    obtain ⟨x,n,_⟩ := AssignedIsolation.priceRows a o date valid r m hit
    rw [empty] at n
    contradiction
  obtain ⟨_,h⟩ := snap
  obtain ⟨ends,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ h
  subst d
  unfold history
  rw [date.2]
  exact BookAvailable.available _ _ _ _ _ found (by simp [Moment.before])
    (by simp [ClaimTransfer.Denominated.line,Moment.before]) no (AssignedIsolation.noPacts a o date valid)

theorem existsHistory : ∃ c, history a o = .ok c := by
  by_cases empty : o.ledger.entries = []
  · obtain ⟨d,snap,_⟩ := ((AssignedExecution.exact a o date).mpr run).2
    exact ⟨_,idle a o date run empty d snap⟩
  obtain ⟨c,_,_,h,_⟩ := active a o date run empty
  exact ⟨c,by unfold history; rw [date.2,h]⟩

end Obligations.Audit.HistoryAvailable
