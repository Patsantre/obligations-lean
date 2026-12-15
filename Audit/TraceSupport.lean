import Audit.StageLinks
import Audit.JournalAudit

namespace Obligations.Audit.TraceSupport
open Discharge Setoff StageLinks
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (seen : Moment)
variable {base rows : List (Record String P)} {ms : List Match}

theorem posted (t : Trace n seen base rows ms) (x : Match) (m : x ∈ ms) :
    ∃ r ∈ rows, JournalRecords.posted n.passive.target seen seen n.id x.passivePart r = true := by
  induction t with
  | start => contradiction
  | add _ y key id time decision _positive ih =>
    rcases List.mem_cons.mp m with rfl | old
    · refine ⟨_,.tail _ (.head _),?_⟩
      have self : seen.before seen = false := by simp [Moment.before]
      simp [JournalRecords.posted,time,ClaimTransfer.Statutory.Evidence.atTime,self]
    obtain ⟨r,h,ok⟩ := ih old
    exact ⟨r,.tail _ (.tail _ h),ok⟩

theorem listed (t : Trace n seen base rows ms)
    (clean : ∀ r ∈ base, r.target ≠ n.passive.target)
    (diff : n.active.target ≠ n.passive.target) (r : Record String P) (m : r ∈ rows)
    (eq : r.target = n.passive.target) :
    ∃ x ∈ ms, x.declaration = n.id ∧ r.extent = .part x.passivePart := by
  induction t with
  | start => exact False.elim (clean r m eq)
  | add _ x key id time decision _positive ih =>
    rcases List.mem_cons.mp m with h | old
    · rw [h] at eq
      exact False.elim (diff eq)
    rcases List.mem_cons.mp old with h | tail
    · exact ⟨x,.head _,id,by rw [h]⟩
    obtain ⟨y,u,yes⟩ := ih tail
    exact ⟨y,.tail _ u,yes⟩

theorem supported {I : Type} [DecidableEq I] (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
    (trace : Trace n a.cut base o.ledger.book.records o.ledger.entries.reverse)
    (known : a.knownThrough = a.cut) (id : o.notice.id = n.id)
    (price : AssignedCoverage.target a = n.passive.target)
    (clean : ∀ r ∈ base, r.target ≠ n.passive.target)
    (diff : n.active.target ≠ n.passive.target) : JournalAudit.supported a o = true := by
  unfold JournalAudit.supported AssignedOrigin.listed AssignedDelta.entries JournalDelta.journal
    JournalRecords.check
  rw [known,id,price,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro r m
    obtain ⟨mem,tag⟩ := List.mem_filter.mp m
    simp at tag
    obtain ⟨x,h,dec,part⟩ := listed n a.cut trace clean diff r mem tag.1
    have e : x ∈ o.ledger.entries.filter (·.declaration == n.id) := List.mem_filter.mpr ⟨MoveDates.reverseMember h,show (x.declaration == n.id) = true by simp [dec]⟩
    exact List.any_eq_true.mpr ⟨x.passivePart,List.mem_map.mpr ⟨x,e,rfl⟩,by simp [part]⟩
  apply List.all_eq_true.mpr
  intro p m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  have mem := (List.mem_filter.mp h).1
  apply List.any_eq_true.mpr
  apply posted n a.cut trace x
  exact MoveDates.reverseMember (by simpa using mem)

end Obligations.Audit.TraceSupport
