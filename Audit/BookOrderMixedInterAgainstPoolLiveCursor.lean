import Audit.BookOrderMixedInterAgainstPoolLiveStock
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
abbrev Price (P : Type) := ClaimTransfer.Denominated P Setoff.Subject
abbrev History (P : Type) (n : Nat) := ClaimTransfer.ChainState String P n

structure Cursor (P : Type) (n : Nat) where
  state : History P n
  stock : Stock

variable {n : Nat}
def marked (kind : Reason) (z : Stock) :=
  size ((z.spent.filter fun m => m.reason == kind).map Mark.part)

def balanced (z : Cursor P n) :=
  let a := z.state.account
  size z.stock.held = a.holderBalance ∧ size z.stock.kept = a.retained ∧
  marked .identity z.stock = a.byIdentity ∧
  marked .cash z.stock + marked .offset z.stock + a.byIdentity = a.discharged

instance (z : Cursor P n) : Decidable (balanced z) := by unfold balanced; infer_instance

def valid (z : Cursor P n) :=
  balanced z ∧ ∀ u, multiplicity z.stock u = if u < n then 1 else 0

def check (z : Cursor P n) := if balanced z then some z else none

theorem checked (x y : Cursor P n) : check x = some y ↔ balanced x ∧ x = y := by
  by_cases h : balanced x <;> simp [check,h]

theorem balance (z : Cursor P n) (h : valid z) :
    size z.stock.held + size z.stock.kept + marked .cash z.stock + marked .offset z.stock +
      marked .identity z.stock = n := by
  obtain ⟨⟨a,b,c,d⟩,_⟩ := h
  have bal := z.state.account.balanced
  have low := z.state.account.withinRemaining
  unfold ClaimTransfer.Account.holderBalance at a
  omega

theorem noReuse (z : Cursor P n) (h : valid z) (u : Nat) :
    hits u (spent z.stock) ≤ 1 ∧
      (0 < hits u (spent z.stock) → hits u z.stock.held = 0 ∧ hits u z.stock.kept = 0) := by
  have eq := h.2 u
  unfold multiplicity at eq
  split at eq <;> omega

variable (f : Price P)
abbrev Reading (f : Price P) := Cursor P f.chain.base.claim.quantity
def start : Reading f :=
  ⟨{account := ClaimTransfer.Account.opening f.chain.base.claim},⟨[⟨0,f.chain.base.claim.quantity⟩],[],[]⟩⟩

theorem start_valid : valid (start f) := by
  constructor
  · simp [balanced,start,size,marked,ClaimTransfer.Account.holderBalance,ClaimTransfer.Account.opening]
  intro u
  simp [start,multiplicity,spent,hits,Portion.has]
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
