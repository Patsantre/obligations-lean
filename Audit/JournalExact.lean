import Audit.StageFresh
import Audit.JournalTotal

namespace Obligations.Audit.JournalExact
open AssignedExecution AssignedCoverage JournalAudit Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)

theorem find (d : Duty String P) (snap : restored a d) :
    o.ledger.book.findDuty (target a) = .ok d := by
  obtain ⟨e,original,fr,_⟩ := valid.2
  cases same_duty a snap original
  obtain ⟨_,h⟩ := snap
  obtain ⟨ends,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ h
  subst d
  let line := a.history.price.line a.cut ends
  let tail := (a.history.other.throughDate a.knownThrough).duties
  have rows : o.ledger.book.duties = line :: tail := by
    rw [fr.2,date.2]
    simp [book,tail,date.2,Book.throughDate,line,ClaimTransfer.Denominated.line,Surety.Moment.before]
  have clear : tail.filter (·.target == target a) = [] := by
    apply Untouched.filtered
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact (beq_eq_false_iff_ne ..).mpr ((AssignedIsolation.separate a o date valid).1 y u)
  have same : line.target = target a := rfl
  simp [Book.findDuty,rows,List.filter,same,clear,pure,Except.pure,line]

theorem clean (d : Duty String P) (snap : restored a d) : fresh a o d = true := by
  by_cases empty : o.ledger.entries = []
  · exact ((read a o d true).mp (JournalAudit.idle a o d date valid empty)).2
  have found := find a o date valid d snap
  have run := (AssignedExecution.exact a o date).mp valid
  have cert := AssignedSetoff.assessed_targets a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  obtain ⟨n,xs,choice,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid empty d snap
  have eq : n.passive.target = target a := (same_notice _ _ choice).2.2.2.2.2.1.trans cert.1
  have all : ∀ s ∈ xs, s.notice = n ∧ a.cut.before s.effective = false ∧ s.decision = a.cut := by
    intro s m
    obtain ⟨sn,_,_,_,_,_,dec,time⟩ := facts s m
    exact ⟨sn,time,dec⟩
  rw [← eq] at found
  have good := StageFresh.replay n a.cut d xs _ _ all found replayed
  exact (Bool.and_eq_true ..).mpr (StageFresh.intervals a.cut d _ o.notice.id (face a) good)

theorem verified (d : Duty String P) (snap : restored a d) : verdict a o d = some true := by
  rw [JournalTotal.total a o date valid d,clean a o date valid d snap]

theorem balance (run : AssignedBar.produced a o) (n : Nat) (full : priceRead a o = .ok n) :
    n = o.retained + o.holderRemaining := by
  have common := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,snap,_⟩ := common.2
  have ok := verified a o date common d snap
  exact (decideBalance a o d date common snap true ok n full).1.mp rfl

end Obligations.Audit.JournalExact
