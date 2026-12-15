import Obligations.ClaimTransferPayment

namespace Obligations.Audit.AccountFlow
open ClaimTransfer
open Surety (Moment)
variable {K P I : Type} {n : Nat}

def Paid (a b : Account K P n) :=
  b.holderBalance ≤ a.holderBalance ∧ b.retained ≤ a.retained ∧ b.byIdentity = a.byIdentity

variable (a : Account K P n)

theorem same : Paid a a := ⟨Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem trans {x y z : Account K P n} (p : Paid x y) (q : Paid y z) : Paid x z :=
  ⟨Nat.le_trans q.1 p.1,Nat.le_trans q.2.1 p.2.1,q.2.2.trans p.2.2⟩

theorem discharged {x y : Account K P n} (h : Paid x y) : x.discharged ≤ y.discharged := by
  have a := x.balanced
  have b := y.balanced
  have c := y.withinRemaining
  have d := x.withinRemaining
  have e := h.1
  have f := h.2.1
  unfold Account.holderBalance at e
  omega

theorem credit (m : Nat) (keep : Bool) : Paid a (a.credit m keep) := by
  have h := a.withinRemaining
  constructor <;> cases keep <;> simp [Account.credit,Account.holderBalance] <;> omega

theorem original (m : Nat) (k : Option Nat) : Paid a (a.payOriginal m k) := by
  unfold Account.payOriginal
  split <;> exact credit a m false

theorem collect (id : K) (agent : P) (m : Nat) : Paid a (a.collectForHolder id agent m) := by
  dsimp only [Account.collectForHolder]
  split <;> exact credit a (min m a.holderBalance) false

theorem named (m : Nat) (k : Option Nat) (b : Account K P n)
    (ok : a.payNamed m k = .ok b) : Paid a b := by
  cases h : a.notifiedPortion with
  | error => simp [Account.payNamed,h,bind,Except.bind] at ok
  | ok pair =>
    rcases pair with ⟨lo,hi⟩
    simp only [Account.payNamed,h,bind,Except.bind,pure,Except.pure] at ok
    split at ok
    · contradiction
    cases ok
    exact credit a (min (m-k.getD 0) lo) false

variable [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem record (who : P) (m : Nat) : Paid a (a.recordReceipt who m) := by
  unfold Account.recordReceipt
  split <;> exact same a

theorem forward (id : K) (lot : AtOld) (r : P) (old fresh : Nat) :
    Paid a (a.forwardLot id lot r old fresh) :=
  trans (credit a fresh false) (record ((a.credit fresh).storeOld id (lot.handOver old fresh)) r (old+min fresh a.holderBalance))

theorem agent (id : K) (lot : AgentReceipt P) (item : I) (r : Payment P I)
    (b : Account K P n) (ok : a.forwardAgent id lot item r = .ok b) : Paid a b := by
  simp only [Account.forwardAgent,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction

  cases ok
  unfold Account.recordReceipt
  split <;> exact same a

variable (f : File K P I) (s : Account K P f.claim.quantity)

theorem third (r : Payment P I) (b) (ok : f.creditThird s r = .ok b) : Paid s b := by
  simp only [File.creditThird,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  split at ok
  · contradiction
  split at ok
  · skip
    cases ok
    split
    · exact trans (original s r.quantity none) (record _ _ _)
    exact original s r.quantity none
  split at ok
  · cases ok
    exact credit s _ true
  contradiction

theorem protectedPayment (holder : P) (r : Payment P I) (m : Nat) (b)
    (ok : f.creditProtected s holder r m = .ok b) : Paid s b := by
  unfold File.creditProtected at ok
  split at ok
  · contradiction
  cases ok
  exact original s m none

end Obligations.Audit.AccountFlow
