import Audit.BatchDirectSeries
import Audit.AssignedBar

namespace Obligations.Audit.BatchClaimChain
open ClaimTransfer SeriesOpening BatchDirectSeries
open BatchHandovers BatchPayments BatchMixedPayments
open ThirdPartyReceipt (effective)
open Surety (Moment)
variable {P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String) (through : Nat)
  (source : String → BatchRepayments.Payment P) (k : String)

def collect : List String → List Deposit
  | [] => []
  | i::is =>
    let tail := collect is
    if BatchRepayments.eligible plan docs through source i && (source i).receipt == k
      then ⟨i,⟨(source i).day,24⟩,(source i).amount⟩ :: tail else tail

theorem same (is : List String) :
    sum Deposit.amount (collect plan docs through source k is) =
      sum id (BatchRepayments.collect plan docs through source k is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [collect,BatchRepayments.collect]
    split <;> simp [sum,ih]

structure FileData (P : Type) where
  cut : Moment
  deposits : List Deposit
  letters : List (Notice String P) := []
  proofs : List (TransferProof String P) := []

variable (c : Cash P Q R) (d : FileData P)
def base := ThirdPartyTitle.ledger c.history.toFile
def seed : Series String P Unit := {base := base c}

def chain : Series String P Unit :=
  {base := {base c with
    completeThrough := d.cut,notices := d.letters,proofs := d.proofs,
    payments := d.deposits.map (entry (seed c) c.history.payment.payer)}}

def price (currency : String) : Denominated P Unit :=
  ⟨chain c d,c.sales.first.id,c.sales.first.dueDay,.money currency,c.firstDuty⟩

def ready := c.sales.buyer ≠ c.sales.seller ∧ (event c).stamp.day < d.cut.day ∧
  verified (chain c d) c.history.payment.payer d.cut d.deposits

private theorem move_eq :
    let b := (chain c d).base
    b.move (Account.opening b.claim) = (base c).atTime (effective c.history.toFile) := by
  intro _
  let l := base c
  let t := effective c.history.toFile
  change l.move (Account.opening l.claim) = l.atTime t
  have no : l.paymentRows t = .ok [] := by
    simp [l,base,ThirdPartyTitle.ledger,File.paymentRows,rowsThrough,pure,Except.pure,bind,Except.bind]
  have time : t.before l.opening = false := by simp [l,t,base,ThirdPartyTitle.ledger,Moment.before]
  have incl : l.includesMove l.proposal.move.effective = true := by
    simp [l,base,ThirdPartyTitle.ledger,File.includesMove,ThirdPartyReceipt.funding,Moment.before]
  have last : l.completeThrough.before t = false := time
  have due : t.before l.proposal.move.effective = false := time
  rw [File.atTime,no,time,incl,last]
  simp only [due]
  change l.move (Account.opening l.claim) = (l.move (Account.opening l.claim) >>= fun a => pure a)
  cases l.move (Account.opening l.claim) <;> rfl

theorem snapshot (r : Answer) (o : ThirdPartyClaims.Outcome P Unit)
    (ok : ready c d) (closed : BatchTitle.closed c r o) (pos : 0 < o.money.third.acquiredPrincipal) :
    ∃ b, (chain c d).atTime d.cut = .ok b ∧ b.account.holder = c.history.payment.payer ∧
      b.account.holderBalance = o.money.third.acquiredPrincipal - sum Deposit.amount d.deposits ∧
      b.account.retained = o.money.third.sellerPrincipal ∧
      b.account.otherUnapplied = sum Deposit.amount d.deposits - o.money.third.acquiredPrincipal := by
  obtain ⟨a,run,passed,holder,share,kept,history⟩ := closed.2.2.2 pos
  obtain ⟨_,_,_,_,over,_⟩ := history []
  have empty : a.otherUnapplied = 0 := by
    change a.discharged + a.otherUnapplied = 0 at over
    omega
  let f := chain c d
  let s : LedgerGrid.State f := {account := a,stages :=
    [⟨f.base.proposal,a.finding,a.holderBalance+a.byIdentity,a.byIdentity⟩]}
  have moved : f.base.move (Account.opening f.base.claim) = .ok a := (move_eq c d).trans run
  have firstRun : f.applyMove (start f) (first f) = .ok s := by
    simp only [Series.applyMove,start,List.isEmpty,if_true,moved,bind,Except.bind,pure,Except.pure,
      passed,Finding.passes]
    simp [s,first,passed,Account.opening]
  obtain ⟨b,eval,g,left,seller,excess⟩ := BatchDirectSeries.read f c.history.payment.payer
    c.history.payment.distinctFromCreditor (Ne.symm c.history.payment.distinctFromDebtor)
    ok.1 d.cut d.deposits ok.2.2 s firstRun ⟨holder,passed,rfl⟩
  refine ⟨b,eval,g.1,by rw [left]; exact congrArg (· - _) share,seller.trans kept,?_⟩
  rw [excess]
  change a.otherUnapplied + (_ - a.holderBalance) = _
  rw [empty,share,Nat.zero_add]
end Obligations.Audit.BatchClaimChain
