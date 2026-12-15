import Audit.PostingCapacity
import Audit.PostingStatement

namespace Obligations.Audit.PostingLimit
open PostingStatement AssignedExecution AssignedCoverage AssignedSetoff PostingReady
open AssignedSlices PriceMaxima ConfirmedCoverage Discharge
open Subsidiary (Portion)
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable {a : AssignedBar.Input P I} (f : Facts a) (l : Setoff.Result P)

theorem balance :
    rest f.g.part.lo f.g.part.hi (closed f.d.case a.cut a.cut) = f.s.account.holderBalance := by
  obtain ⟨xs,obs,same⟩ := summary a.cut a.history.price _ f.d f.snap
  have grant := (a.history.price.snapshot_trace a.cut _ f.d f.snap).1
  have left := (ChainReconciliation.shares _ _ _ _ grant xs obs f.state).1
  obtain ⟨_,q,_⟩ := ChainSlices.pieces a.cut xs f.g.part _
    (ChainBalance.bounds _ _ _ grant xs obs) (PriorPeak.exact _ _ _ grant xs obs)
  unfold rest at q ⊢
  rw [same]
  exact q.trans left

theorem find (n : Setoff.Notice P) (passive : n.passive.target = target a)
    (run : Setoff.postAssigned (book a f.d) n f.s.account.holder a.cut = .ok l) :
    l.book.findDuty n.passive.target = .ok f.d := by
  have frame := (Setoff.postAssigned_frame _ _ _ _ _ run).2
  obtain ⟨ends,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ f.snap
  let line := a.history.price.line a.cut ends
  let tail := (a.history.other.throughDate a.cut).duties
  have rows : l.book.duties = line :: tail := by
    rw [frame]
    simp [book,tail,eq,Book.throughDate,line,ClaimTransfer.Denominated.line,Moment.before]
  have clear : tail.filter (·.target == target a) = [] := by
    apply Untouched.filtered
    intro x m
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    apply (beq_eq_false_iff_ne ..).mpr
    change y.target ≠ target a
    intro h
    have bad : a.history.other.duties.any (·.target == target a) = true :=
      List.any_eq_true.mpr ⟨y,u,by simp [h]⟩
    have isolated : priceCollision a.history.other (target a) = false := f.ok.2.2.2.2.2.2
    simp [priceCollision,bad] at isolated
  have same : line.target = target a := rfl
  rw [passive,eq]
  simp [Book.findDuty,rows,List.filter,same,clear,pure,Except.pure,line]

def trial := trials (book a f.d) f.s.account.holder a.history.notice f.asked
    (AssignedSetoff.intersect f.g.part f.range) a.reading.1 f.counter a.history.basis.arisen a.cut

theorem bound (m : Setoff.Notice P) (delivery : m.delivered = some a.cut)
    (passive : m.passive.target = target a) (t : Option Moment) (ok : trial f m t = .ok l) :
    l.applied a.history.notice.id ≤ f.s.account.holderBalance := by
  unfold trial trials postAtBoundary at ok
  cases e : eligible a.reading.1 m f.counter a.history.basis.arisen a.cut t with
  | error err => simp [e,bind,Except.bind] at ok
  | ok amount =>
    simp only [e,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · cases Except.ok.inj ok
      exact Nat.zero_le _
    let p := AssignedSetoff.intersect f.g.part f.range
    let n := limited m (activePortion f.asked amount) p
    have run : Setoff.postAssigned (book a f.d) n f.s.account.holder a.cut = .ok l := by
      change (Setoff.postAssigned (book a f.d) n f.s.account.holder a.cut).mapError Issue.history = .ok l at ok
      cases h : Setoff.postAssigned (book a f.d) n f.s.account.holder a.cut <;>
        simp [h,Except.mapError] at ok ⊢
      exact ok
    rw [← balance f]
    apply PostingCapacity.capacity _ n _ _ _ _ p f.g.part _ delivery rfl _ run (find f l n passive run)
    intro u hit
    simp [p,AssignedSetoff.intersect,Portion.has] at hit ⊢
    omega

theorem selected (r : BoundaryAgreement.Trial P) (d : ClaimTransfer.Defences.NoticeDates)
    (n : Setoff.Notice P) (scope : EarlyScope) (ok : BoundaryAgreement.ready r d n scope l) :
    r n d.certain = .ok l ∨ r {n with activeEarlyByLaw := none} d.certain = .ok l := by
  cases h : n.activeEarlyByLaw <;> cases scope <;> simp only [BoundaryAgreement.ready,h] at ok
  all_goals first | exact .inl ok.1 | exact .inr ok.1 | exact .inl ok.1.1

def agreed := BoundaryAgreement.ready (trial f) f.dates a.history.notice a.reading.2 l

theorem automatic (ok : agreed f l) : l.applied a.history.notice.id ≤ f.s.account.holderBalance := by
  have passive : a.history.notice.passive.target = target a := f.ok.2.2.1
  rcases selected l (trial f) f.dates a.history.notice a.reading.2 ok with full | ordinary
  · exact bound f l _ f.date.1 passive _ full
  exact bound f l {a.history.notice with activeEarlyByLaw := none} f.date.1 passive _ ordinary

theorem exact : agreed f l ↔ admissible f l :=
  ⟨fun ok => ⟨ok,automatic f l ok⟩,fun h => h.1⟩

theorem statement : agreed f l ↔
    ∃ r report, AssignedExecution.shared a r ∧ r.ledger = l ∧
      AssignedSlices.read a r = .ok report ∧ CoveredStatement.report a r = some report ∧
      priceRead a r = .ok (r.retained + r.holderRemaining) ∧ CoveredStatement.exact r report :=
  (exact f l).trans (PostingStatement.statement f l)

end Obligations.Audit.PostingLimit
