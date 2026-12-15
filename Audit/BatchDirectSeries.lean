import Audit.BatchRepayments
import Audit.SeriesOpening

namespace Obligations.Audit.BatchDirectSeries
open ClaimTransfer SeriesOpening LedgerGrid
open BatchPayments (sum)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
structure Deposit where
  id : String
  time : Moment
  amount : Nat

variable (c : Series String P Unit) (p : P)
def entry (d : Deposit) : LedgerGrid.Row String P Unit :=
  ⟨c.base.claim.id,d.id,d.time,.payAllocated ⟨c.base.claim.debtor,p,(),d.amount,false⟩ 0⟩

def good (s : State c) :=
  s.account.holder = p ∧ s.account.finding = .passed ∧ s.stages.length = 1

private theorem finding (f : File String P Unit) (a b : Account String P f.claim.quantity)
    (id : String) (t : Moment) (x : Nat) (passed : a.finding = .passed)
    (diff : a.holder ≠ f.claim.creditor) (newParty : f.claim.debtor ≠ a.holder)
    (run : f.post a ⟨f.claim.id,id,t,.payAllocated ⟨f.claim.debtor,a.holder,(),x,false⟩ 0⟩ =
      .ok b) : b.finding = .passed := by
  by_cases used : a.remaining - (a.remaining - min (a.remaining - a.retained) x) = 0 <;>
    by_cases zero : x = 0 <;>
    simp [File.post,Posting.selfPayment,File.pay,File.payHolder,Account.payOriginal,Account.recordReceipt,
      Account.credit,Account.holderBalance,diff,newParty,passed,Finding.passes,
      Finding.protectsAssignorNotice,zero,used,Nat.not_lt_zero,Option.any,pure,Except.pure,bind,Except.bind] at run <;>
    cases run <;> rfl

theorem step (diff : p ≠ c.base.claim.creditor) (buyer : c.base.claim.debtor ≠ p)
  (old : c.base.claim.debtor ≠ c.base.claim.creditor)
    (d : Deposit) (s : State c) (h : good c p s) :
    ∃ b, c.post s (entry c p d) = .ok b ∧ good c p b ∧
      b.account.holderBalance = s.account.holderBalance - d.amount ∧
      b.account.retained = s.account.retained ∧
      b.account.otherUnapplied = s.account.otherUnapplied + (d.amount - s.account.holderBalance) := by
  obtain ⟨holder,passed,len⟩ := h
  subst p
  have eq := File.postDesignated c.base s.account d.id d.time d.amount false passed diff buyer old
  change (c.base.post s.account (entry c s.account.holder d)).map _ = _ at eq
  cases run : c.base.post s.account (entry c s.account.holder d) with
  | error e => rw [run] at eq; contradiction
  | ok a =>
    have ok := finding c.base s.account a d.id d.time d.amount passed diff buyer run
    rw [run] at eq
    simp only [Except.map,Except.ok.injEq,Prod.mk.injEq] at eq
    let b := {s with account := a,collectionParties :=
      if (a.atOld.lookup d.id).isSome then (d.id,(c.base.claim.creditor,c.base.proposal.move.toParty)) ::
        s.collectionParties else s.collectionParties}
    have post : c.post s (entry c s.account.holder d) = .ok b := by
      have no : (entry c s.account.holder d).event.selfPayment = false := by
        simp [entry,Posting.selfPayment,(beq_eq_false_iff_ne _ _).mpr buyer]
      simp only [Series.post,no,Bool.false_eq_true,if_false,len,Nat.le_refl,if_true,
        run,pure,Except.pure,bind,Except.bind]
      rfl
    obtain ⟨who,remaining,kept,_,over⟩ := eq
    refine ⟨b,post,⟨who,ok,len⟩,?_,kept,?_⟩
    · change a.holderBalance = _
      rw [Account.holderBalance,remaining,kept]
      simp [Account.credit,Account.holderBalance]
      omega
    · change a.otherUnapplied = _
      rw [over]
      simp [Account.credit]
      omega

theorem many (diff : p ≠ c.base.claim.creditor) (buyer : c.base.claim.debtor ≠ p)
    (old : c.base.claim.debtor ≠ c.base.claim.creditor)
    (ds : List Deposit) (s : State c) (h : good c p s) :
    ∃ b, resumeFrom c [] (ds.map (entry c p)) s = .ok b ∧ good c p b ∧
      b.account.holderBalance = s.account.holderBalance - sum Deposit.amount ds ∧
      b.account.retained = s.account.retained ∧
      b.account.otherUnapplied = s.account.otherUnapplied +
        (sum Deposit.amount ds - s.account.holderBalance) := by
  induction ds generalizing s with
  | nil => exact ⟨s,rfl,h,by simp [sum],rfl,by simp [sum]⟩
  | cons d ds ih =>
    obtain ⟨a,post,ag,left,kept,over⟩ := step c p diff buyer old d s h
    obtain ⟨b,rest,bg,endBal,seller,excess⟩ := ih a ag
    have act : process c (entry c p d) ⟨[],s⟩ = .ok (.yield ⟨[],a⟩) := by
      change (c.post s (entry c p d) >>= fun z => pure (ForInStep.yield (⟨[],z⟩ : Cursor c))) = _
      rw [post]; rfl
    refine ⟨b,?_,bg,?_,seller.trans kept,?_⟩
    · simp only [resumeFrom,List.map,List.forIn.loop,act,bind,Except.bind] at rest ⊢
      exact rest
    · rw [sum,endBal,left]; omega
    · rw [sum,excess,over,left]; omega

def verified (t : Moment) (ds : List Deposit) :=
  c.movesThrough t = .ok [first c] ∧
  c.base.paymentRows t = .ok (ds.map (entry c p)) ∧ ready c (ds.map (entry c p)) = true

theorem read (diff : p ≠ c.base.claim.creditor) (buyer : c.base.claim.debtor ≠ p)
    (old : c.base.claim.debtor ≠ c.base.claim.creditor) (t : Moment) (ds : List Deposit)
    (check : verified c p t ds) (s : State c)
    (run : c.applyMove (start c) (first c) = .ok s) (h : good c p s) :
    ∃ b, c.atTime t = .ok b ∧ good c p b ∧
      b.account.holderBalance = s.account.holderBalance - sum Deposit.amount ds ∧
      b.account.retained = s.account.retained ∧
      b.account.otherUnapplied = s.account.otherUnapplied +
        (sum Deposit.amount ds - s.account.holderBalance) := by
  obtain ⟨moves,rows,time⟩ := check
  rw [eq_compute,compute,moves,rows]
  change ∃ b, resumeFrom c [first c] (ds.map (entry c p)) (start c) = .ok b ∧ _
  rw [factor c [] _ time s run]
  exact many c p diff buyer old ds s h

end Obligations.Audit.BatchDirectSeries
