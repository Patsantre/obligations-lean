import Audit.BookCoherenceForm
namespace Obligations.Audit.BookFill
open Consistency ClaimTransfer Formality
open Surety (Moment ConsecutivePayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (d : Surety.Distribution) (m : Resale Id Party)
  (onDay : Nat) (cut : Moment) (g : DealFacts Id Party) (acct : Collection Id Party d)

set_option maxHeartbeats 1200000
theorem transfer_projection (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct)
    (why : Option FormBarrier) (s : Account Id Party d.remaining.surety)
    (hit : (revised (titleFile p d m cut g) g.third.acquired why).onTransfer = .ok s)
    (passed : s.finding.passes = true) :
    (⟨s.holder,s.holderBalance,s.retained,s.otherUnapplied,s.discharged⟩ :
      ClaimTransferConsistency.Result Party) = assignedValue d m := by
  have self : m.effective.before m.effective = false := by simp [Moment.before]
  have after : g.received.before m.effective = false := by
    have order := ok.receiptAfter
    simp [Moment.before] at order ⊢
    omega
  have later : g.third.acquired.before m.effective = false := by
    have order := ok.rivalLater
    simp [Moment.before] at order ⊢
    omega
  have pos : 0 < min m.quantity d.remaining.surety := Nat.lt_min.mpr ⟨deal.portion,deal.positive⟩
  simp [File.onTransfer,revised,titleFile,assigned,File.atTime,File.includesMove,File.paymentRows,
    rowsThrough,List.filter,File.move,Scope.divide,Portion.resolve,Division.forDestination,
    Account.afterAcquisition,deal.external,Nat.ne_of_gt pos,self,after,later,Account.opening,pure,Except.pure,bind,Except.bind] at hit
  repeat' first | split at hit | contradiction | cases hit
  rename_i _ h
  split at h
  · contradiction
  split at h <;> cases h
  · change _ = true at passed
    simp_all only [Bool.false_eq_true]
  simp [assignedValue,Account.holderBalance]
  omega

end Obligations.Audit.BookFill
