import Audit.BookOrderMixedInterAgainstPoolLiveBook
import Audit.FileFlow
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
open ClaimTransfer FileFlow
theorem divisionAmount (d : Division) (dest : DestinationChange) (money consent : Bool)
    (out : Division) (run : d.forDestination dest money consent = .ok out) :
    out.assigned = 0 ∨ out.assigned = d.assigned := by
  simp only [Division.forDestination,ok_bind,pure,Except.pure] at run
  repeat' first | split at run | contradiction
  all_goals cases run <;> simp

variable (f : Price P) (z y : Reading f) (x : Next P)
theorem subsequent (prior : z.state.stages.isEmpty = false)
    (run : advance f z (.assign x) = some y) :
    ∃ a, y.state.stages = z.state.stages ++ [a] ∧
      (a.quantity = 0 ∨ a.quantity = z.state.account.holderBalance) := by
  cases e : f.chain.applyMove z.state x with
  | error => simp [advance,e,Except.toOption] at run
  | ok s =>
    simp [advance,e,Except.toOption,checked] at run
    obtain ⟨_,rfl⟩ := run
    simp only [Series.applyMove,prior,Bool.false_eq_true,if_false,ok_bind,err_bind,pure,Except.pure] at e
    repeat' first | split at e | contradiction
    all_goals
      obtain ⟨finding,_,h⟩ := (bind_ok ..).mp e
      split at h
      · cases h; exact ⟨_,rfl,.inl rfl⟩
      obtain ⟨d,hd,g⟩ := (bind_ok ..).mp h
      split at g
      · cases g; exact ⟨_,rfl,.inl rfl⟩
      obtain ⟨_,_,eq⟩ := (bind_ok ..).mp g
      cases eq
      exact ⟨_,rfl,divisionAmount _ _ _ _ _ hd⟩
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
