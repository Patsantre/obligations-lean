import Audit.BatchCounterDelta
import Audit.JournalTotal

namespace Obligations.Audit.BatchCounterCarry
open BatchPayments BatchCounterSeries AssignedExecution Setoff
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

def row (k : Debt P) (seen : Moment) (id key : String) (m : Match) : Discharge.Record String P :=
  ⟨k,key,m.effective,.part m.activePart,.decided true seen,.setoff id⟩

inductive Copies (k : Debt P) (seen : Moment) (id : String) :
    Records P → List Match → Prop where
  | nil : Copies k seen id [] []
  | cons {rs ms} (tail : Copies k seen id rs ms) (m : Match) (key : String)
      (tag : m.declaration = id) (time : seen.before m.effective = false)
      (decision : m.decision = seen) (positive : 0 < m.units) :
      Copies k seen id (row k seen id key m :: rs) (m :: ms)

theorem clean (k : Debt P) (id : String) (b : Discharge.Book String P) :
    (sourceBook b [id]).records.filter (volume k id) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r mem
  obtain ⟨mem,h⟩ := List.mem_filter.mp mem
  simp [volume] at h
  have tag := h.2
  have keep := (List.mem_filter.mp mem).2
  simp [tag,List.contains,List.elem] at keep

theorem copies (n : Notice P) (seen : Moment) (b : Discharge.Book String P)
    (rs : Records P) (ms : List Match)
    (trace : StageLinks.Trace n seen (sourceBook b [n.id]).records rs ms)
    (diff : n.active.target ≠ n.passive.target) :
    Copies n.active.target seen n.id (rs.filter (volume n.active.target n.id)) ms := by
  induction trace with
  | start => rw [clean]; exact .nil
  | add _ m key tag time decision pos ih =>
    have no : (n.passive.target == n.active.target) = false :=
      (beq_eq_false_iff_ne ..).mpr (Ne.symm diff)
    simp only [List.filter,volume,beq_self_eq_true,no,Bool.false_and,Bool.and_true,if_true,
      Bool.false_eq_true,if_false]
    exact .cons ih m key tag time decision pos

theorem assigned (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
    (date : AssignedBar.delivered a) (run : AssignedBar.produced a o) :
    Copies a.history.notice.active.target a.cut a.history.notice.id
      (o.ledger.book.records.filter (volume a.history.notice.active.target a.history.notice.id))
      o.ledger.entries.reverse := by
  by_cases empty : o.ledger.entries = []
  · obtain ⟨extra,h,len⟩ := AssignedBar.records a o run
    rw [empty] at len
    cases extra with
    | nil =>
      rw [h,empty,List.nil_append,AssignedBar.prior,clean]
      exact .nil
    | cons => simp at len
  have valid := (AssignedExecution.exact a o date).mpr run
  have cert := AssignedSetoff.assessed_targets a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  obtain ⟨counter,found⟩ := cert.2.resolve_left empty
  have diff := JournalTotal.separated a o date valid counter found
  obtain ⟨d,snap,_⟩ := valid.2
  obtain ⟨n,xs,choice,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid empty d snap
  obtain ⟨id,_,_,_,act,pas,_⟩ := same_notice _ _ choice
  have all : ∀ s ∈ xs, s.notice = n ∧ a.cut.before s.effective = false ∧ s.decision = a.cut := by
    intro s m
    obtain ⟨sn,_,_,_,_,_,dec,time⟩ := facts s m
    exact ⟨sn,time,dec⟩
  have trace := StageLinks.replay n a.cut xs _ _ all replayed
  rw [← act,← id]
  exact copies n a.cut _ _ _ trace (by rw [act,pas,cert.1]; exact diff)

end Obligations.Audit.BatchCounterCarry
