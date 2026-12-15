import Audit.Untouched
import Audit.AssignedIsolation

namespace Obligations.Audit.IdleReconciliation
open AssignedExecution AssignedCoverage AssignedIsolation ConfirmedCoverage
open Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)

theorem unchanged (empty : o.ledger.entries = []) (d : Duty String P) (snap : restored a d)
    (c : Delay.Case String P) (hist : history a o = .ok c) : c = d.case := by
  have found := AssignedDelta.duty a o d c date valid snap hist
  have no (r) (m : r ∈ o.ledger.book.records) (hit : r.target = target a) : False := by
    obtain ⟨x,n,_⟩ := priceRows a o date valid r m hit
    rw [empty] at n
    contradiction
  have ends := Untouched.ends o.ledger.book (target a) a.cut a.knownThrough d c found hist no
    (noPacts a o date valid)
  have frame := (o.ledger.book.history_preserves_facts _ _ _ _ _ found hist).2
  obtain ⟨_,h⟩ := snap
  obtain ⟨_,eq⟩ := ClaimTransfer.Denominated.snapshot_line _ _ _ _ h
  rw [ends,eq] at frame
  rw [eq]
  exact frame

theorem reconcile (empty : o.ledger.entries = []) (n : Nat) (read : priceRead a o = .ok n) :
    n = o.retained + o.holderBefore ∧ n = o.retained + o.holderRemaining := by
  obtain ⟨c,hist,_⟩ := observed a o date valid n read
  obtain ⟨d,snap,bal,_⟩ := AssignedGrowth.reconcile a o date valid n read c hist
  rw [unchanged a o date valid empty d snap c hist] at bal
  have gain : AssignedGrowth.gain a d d.case = 0 := by
    unfold AssignedGrowth.gain
    rw [date.2]
    have eq := BookGrowth.count (face a) (closed d.case a.cut a.cut) (closed d.case a.cut a.cut)
      (fun _ m => m)
    omega
  rw [gain,Nat.add_zero] at bal
  exact ⟨bal,by simpa [AssignedSetoff.Result.holderRemaining,AssignedSetoff.Result.applied,
    Setoff.Result.applied,empty] using bal⟩

theorem wrongRecipient (wrong : a.history.notice.recipient ≠ o.holder)
    (n : Nat) (read : priceRead a o = .ok n) :
    n = o.retained + o.holderBefore ∧ n = o.retained + o.holderRemaining :=
  reconcile a o date valid (other_recipient a o valid wrong).1 n read

theorem barred (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true)
    (n : Nat) (read : priceRead a o = .ok n) :
    n = o.retained + o.holderBefore ∧ n = o.retained + o.holderRemaining :=
  reconcile a o date valid (AssignedBar.barred a o date ((AssignedExecution.exact a o date).mp valid) expired) n read

end Obligations.Audit.IdleReconciliation
