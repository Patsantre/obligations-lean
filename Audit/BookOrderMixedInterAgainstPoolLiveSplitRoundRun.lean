import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundSelect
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
inductive Event (P : Type) where
  | transfer (x : Sale P)
  | wire (x : Wire P)
  | offset (q : Request P)

variable (b : Base P) (letters : List (Letter P))
def step (w : Journal P) : Event P → Option (Journal P)
  | .transfer x => addSale b w x
  | .wire x => receive b w letters x
  | .offset q => select b w letters q

def run : Journal P → List (Event P) → Option (Journal P)
  | w,[] => some w
  | w,x :: xs => (step b letters w x).bind fun y => run y xs

def safe (rows : Rows P) (w : Journal P) :=
  sound b.origin.history.price.chain.base.claim.quantity w.page.record.sheet ∧
  PairedRecords rows w.page.core.rows w.page.core.entries ∧
  ∀ r ∈ w.receipts, balanced r

theorem received (w z : Journal P) (x : Wire P) (h : receive b w letters x = some z) :
    ∃ ok, z = applyCash w x ok := by
  unfold receive at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · exact ⟨false,(Option.some.inj h).symm⟩
  cases e : protectedAt b w letters x with
  | none => simp [e] at h
  | some ok => exact ⟨ok,by simp [e] at h; exact h.symm⟩

theorem advance {rows : Rows P} (w z : Journal P) (x : Event P)
    (v : safe b rows w) (h : step b letters w x = some z) : safe b rows z := by
  obtain ⟨s,pair,rs⟩ := v
  cases x with
  | transfer x =>
    obtain ⟨a,c,r,_⟩ := sale_safe _ _ _ _ h s
    exact ⟨a,c.symm ▸ pair,by rw [r]; exact rs⟩
  | wire x =>
    obtain ⟨ok,rfl⟩ := received b letters _ _ x h
    obtain ⟨a,_,r,e,k,_⟩ := cash_safe w x ok s
    refine ⟨a,pair,?_⟩
    rw [e,List.forall_mem_cons]
    exact ⟨k,rs⟩
  | offset q =>
    obtain ⟨a,_,_,posted',e,_⟩ := selected b w z letters q h
    obtain ⟨s',p',_⟩ := posted_safe _ _ _ _ posted' s pair
    exact ⟨s',p',by rw [e]; exact rs⟩

theorem invariant {rows : Rows P} (w z : Journal P) (xs : List (Event P))
    (v : safe b rows w) (h : run b letters w xs = some z) : safe b rows z := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; exact v
  | cons x xs ih =>
    cases e : step b letters w x with
    | none => simp [run,e] at h
    | some y =>
      rw [run,e] at h
      exact ih y (advance b letters _ _ _ v e) h
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
