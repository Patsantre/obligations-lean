import Audit.BatchAfterBook

namespace Obligations.Audit.BatchAfterPayment
open BatchPayments BatchTitleBook BatchAfterBook BatchMixedPayments BatchAssigned BatchHandovers
open ClaimTransferConsistency (credited)
open WireConsistency (Reading)
variable {P Q R : Type} [DecidableEq P]

/-- Денежная проекция на дату заявления. Реквизиты уведомлений
и взаимоотношения кредиторов из этой проекции не восстанавливаются. -/
def opening (z : AssignedSetoff.Result P) (n previous used over : Nat)
    (a : ClaimTransfer.Account String P n) :=
  a.holder = z.holder ∧ a.retained = z.retained ∧ a.holderBalance = z.holderRemaining ∧
  a.discharged = previous + used ∧ a.otherUnapplied = over

theorem start (z : AssignedSetoff.Result P) (n previous used over : Nat)
    (h : z.retained + previous + used + z.holderRemaining = n) :
    ∃ a, opening z n previous used over a := by
  let a : ClaimTransfer.Account String P n :=
    {finding := .passed,holder := z.holder,retained := z.retained,remaining := z.retained + z.holderRemaining,
     discharged := previous + used,otherUnapplied := over,balanced := by omega,
     withinRemaining := Nat.le_add_right ..,identityWithin := Nat.zero_le _}
  exact ⟨a,rfl,rfl,by simp [a,ClaimTransfer.Account.holderBalance]; omega,rfl,rfl⟩

private theorem close_numbers (a b : Row) (k : String) (u left more : Nat)
    (id : b.receipt = k) (share : b.acquired = a.acquired)
    (paid : b.later = a.later + more) (balance : a.repaid + u + left = a.acquired) :
    let v := adjust k u b
    v.paid = a.repaid + min more left ∧
    v.excess = a.excess + (more - left) ∧ v.left = left - more ∧
    v.paid + u + v.left = a.acquired := by
  simp only [adjust,id,if_true,Closing.paid,Closing.principal,Closing.excess,Closing.left,
    Row.repaid,Row.excess,share,paid] at *
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem post (z : AssignedSetoff.Result P) (n previous used over : Nat)
    (a : ClaimTransfer.Account String P n) (h : opening z n previous used over a)
    (xs : List Nat) :
    let b := credited a (direct xs)
    b.holder = z.holder ∧ b.retained = z.retained ∧
    b.holderBalance = z.holderRemaining - sum id xs ∧
    b.otherUnapplied = over + (sum id xs - z.holderRemaining) ∧
    b.discharged = previous + min (sum id xs) z.holderRemaining + used := by
  obtain ⟨who,seller,share,done,excess⟩ := h
  obtain ⟨left,right,unapplied,holder⟩ := ClaimTransferConsistency.credit_history a (direct xs)
  obtain ⟨cash,zero⟩ := direct_sum xs
  rw [cash,share] at left
  rw [zero,Nat.sub_zero,seller] at right
  rw [cash,zero,excess,share,Nat.zero_sub,Nat.add_zero] at unapplied
  refine ⟨holder.trans who,right,left,unapplied,?_⟩
  have one := a.balanced
  have two := (credited a (direct xs)).balanced
  have low := a.withinRemaining
  have high := (credited a (direct xs)).withinRemaining
  unfold ClaimTransfer.Account.holderBalance at share left
  omega

variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids : List String)
  (k : String) (c : Cash P Q R) (q : Request P) (reading : Reading)
  (z : AssignedSetoff.Result P) (r : Answer) (day : Nat)

def settled :=
  let p := row (payments plan docs source ids q) k r (.cash c)
  let used := z.ledger.applied q.notice.id
  let later := BatchAfterDates.interval plan docs source k q.day day (BatchWires.unique ids)
  let v := adjust k used (row (BatchRepayments.follow plan docs day source ids) k r (.cash c))
  let n := (balances c).first
  v.paid = p.repaid + min (sum id later) z.holderRemaining ∧
  v.excess = p.excess + (sum id later - z.holderRemaining) ∧
  v.left = z.holderRemaining - sum id later ∧
  v.paid + used + v.left = p.acquired ∧
  z.retained + v.paid + used + v.left = n ∧
  (∃ a, opening z n p.repaid used p.excess a) ∧
  ∀ a, opening z n p.repaid used p.excess a →
    let b := credited a (direct later)
    b.holder = c.history.payment.payer ∧ b.retained = z.retained ∧
    b.holderBalance = v.left ∧ b.otherUnapplied = v.excess ∧ b.discharged = v.paid + used

theorem close (ok : outcome plan docs source ids k c q reading z r)
    (positive : 0 < q.day) (time : q.day ≤ day) :
    settled plan docs source ids k c q z r day := by
  obtain ⟨_,who,_,_,balance,_,initial,_⟩ := ok
  let before := row (payments plan docs source ids q) k r (.cash c)
  let after := row (BatchRepayments.follow plan docs day source ids) k r (.cash c)
  have interval := BatchAfterDates.split plan docs source k q.day day positive time ids
  obtain ⟨paid,over,left,full⟩ := close_numbers before after k (z.ledger.applied q.notice.id)
    z.holderRemaining (BatchAfterDates.extra plan docs source k q.day day ids) rfl rfl interval balance
  refine ⟨paid,over,left,full,?_,start _ _ _ _ _ initial,?_⟩
  · rw [Nat.add_assoc,Nat.add_assoc,← Nat.add_assoc _ _ (Closing.left _),full]
    rw [← balance,← Nat.add_assoc,← Nat.add_assoc]
    exact initial
  intro a h
  have step := post z _ _ _ _ a h
    (BatchAfterDates.interval plan docs source k q.day day (BatchWires.unique ids))
  obtain ⟨holder,seller,rest,extra,done⟩ := step
  exact ⟨holder.trans who,seller,rest.trans left.symm,extra.trans over.symm,
    done.trans (congrArg (· + _) paid.symm)⟩

end Obligations.Audit.BatchAfterPayment
