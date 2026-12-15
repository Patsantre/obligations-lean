import Audit.BookOrderMixedInterAgainstAll
import Audit.PostingStatement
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
open BoundaryAgreement
open AssignedSetoff (Reading EarlyScope)
abbrev Dates := ClaimTransfer.Defences.NoticeDates

def selectTrial (f : Trial P) (d : Dates) (n : Setoff.Notice P) (early : EarlyScope) :=
  (AssignedSetoff.chooseEarly (p := fun _ => True) n early fun m _ =>
    AssignedSetoff.compareDates d fun t =>
      AssignedSetoff.certified (f m t) (fun _ => True) (fun _ _ => trivial)).map Subtype.val

theorem selected (f : Trial P) (d : Dates) (n : Setoff.Notice P) (early : EarlyScope)
    (out : Setoff.Result P) : selectTrial f d n early = .ok out ↔
      BoundaryAgreement.ready f d n early out := by
  let ok : ∀ m : Setoff.Notice P, (m = n ∨ m = {n with activeEarlyByLaw := none}) →
      ∀ t v, f m t = .ok v → True := fun _ _ _ _ _ => trivial
  constructor
  · intro h
    unfold selectTrial at h
    cases e : AssignedSetoff.chooseEarly (p := fun _ => True) n early (fun m _ =>
        AssignedSetoff.compareDates d fun t =>
          AssignedSetoff.certified (f m t) (fun _ => True) (fun _ _ => trivial)) with
    | error => simp [e,Except.map] at h
    | ok z =>
      simp only [e,Except.map,Except.ok.injEq] at h
      exact h ▸ reflectChoice (p := fun _ => True) f d n early ok z e
  intro h
  obtain ⟨_,v⟩ := liftChoice (p := fun _ => True) f d n early out h ok
  exact congrArg (Except.map Subtype.val) v

theorem fromTrial (f : Trial P) (d : Dates) (n : Setoff.Notice P) (early : EarlyScope)
    (out : Setoff.Result P) (ok : BoundaryAgreement.ready f d n early out) :
    f n d.certain = .ok out ∨ f {n with activeEarlyByLaw := none} d.certain = .ok out := by
  cases h : n.activeEarlyByLaw with
  | none => simp only [BoundaryAgreement.ready,h] at ok; exact .inl ok.1
  | some t =>
    cases early <;> simp only [BoundaryAgreement.ready,h] at ok
    · exact .inl ok.1.1
    · exact .inr ok.1
    exact .inl ok.1
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
