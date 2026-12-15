import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundDebit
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
variable (a : P) (t : Moment)
def applyAll : Sheet P → List Setoff.Match → Option (Sheet P)
  | w,[] => some w
  | w,m :: ms => (debit a t w m).bind fun y => applyAll y ms

theorem exactAll {n : Nat} (ms : List Setoff.Match) (w y : Sheet P)
    (v : sound n w) (h : applyAll a t w ms = some y) (i : Nat) :
    sound n y ∧ loss a w y (ms.foldl (fun x m => x+m.units) i - i) ∧
      i ≤ ms.foldl (fun x m => x+m.units) i := by
  induction ms generalizing w i with
  | nil =>
    cases Option.some.inj h
    simp [v,loss]
  | cons m ms ih =>
    cases e : debit a t w m with
    | none => simp [applyAll,e] at h
    | some z =>
      rw [applyAll,e] at h
      obtain ⟨s,x,u,b⟩ := exactDebit _ _ v e
      obtain ⟨r,⟨j,k,c⟩,le⟩ := ih z s h (i+m.units)
      simp only [List.foldl]
      refine ⟨r,⟨by omega,by omega,fun p ne => (c p ne).trans (b p ne)⟩,by omega⟩

theorem exactAmount {n : Nat} (p : Live.Plan P) (l : Setoff.Result P) (w y : Sheet P)
    (v : sound n w) (h : applyAll a t w l.entries = some y)
    (ids : ∀ m ∈ l.entries, m.declaration = p.a.history.notice.id) :
    sound n y ∧ loss a w y (used p l) := by
  have g := exactAll a t _ _ _ v h 0
  have same (ms : List Setoff.Match) (e : ∀ m ∈ ms, m.declaration = p.a.history.notice.id) :
      ms.filter (·.declaration == p.a.history.notice.id) = ms := by
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.forall_mem_cons] at e
      simp [List.filter_cons,e.1,ih e.2]
  simpa [used,Setoff.Result.applied,same _ ids] using g
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
