import Audit.BookOrderMixedInterHolderFormerIntegrity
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable {s : Sale P} {ns : Notices P} {seen : Moment} {b : Ledger P} {xs : Queue P}
    {r : Relation} {z : Record P}

theorem rowScope {ps ls : Lines P} (all : allocated s ns b r ps ls)
    (p : Ticket P) (x : Answer) (m : (p,x) ∈ ls) :
    ∃ ys, charged s ns b r ys p x := by
  induction ls generalizing ps with
  | nil => cases m
  | cons y ys ih =>
    rw [allocated] at all
    rcases List.mem_cons.mp m with e|k
    · subst y; exact ⟨_,all.1⟩
    exact ih all.2 k

theorem facts (h : history s ns seen b xs r z) (p : Ticket P) (m : p ∈ xs) :
    p.payment.payment.cash ≠ 0 ∧ s.proposal.move.debtor ≠ s.proposal.move.fromParty ∧
    s.proposal.move.fromParty ≠ s.proposal.move.toParty := by
  have a := h.1
  simp only [readySale,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at a
  exact ⟨Nat.ne_of_gt (a.2 p m).1.1,a.1.1.1.1.2.1,a.1.1.1.1.2.2.1⟩

def ordinary (s : Sale P) {n : Nat} (a : ClaimTransfer.Account String P n) :=
  a.holder = s.proposal.move.toParty ∧ a.finding.passes = true ∧ a.canStillPayOld = false

theorem noCredit (h : history s ns seen b xs r z) (p : Ticket P) (m : p ∈ z.wrong)
    (id : String) (a : ClaimTransfer.Account String P (instrument s p r).claim.quantity)
    (o : ordinary s a) :
    (∀ x, (p,x) ∉ z.lines) ∧ ∃ c, ((instrument s p r).post a (receipt s p id)).toOption = some c ∧
      c.remaining = a.remaining ∧ c.discharged = a.discharged ∧ c.holderBalance = a.holderBalance := by
  obtain ⟨mem,bad⟩ := (partitioned h.2.2.1 p).2.1.mp m
  have after : r (transfer s,point p) = true := by
    cases t : r (transfer s,point p) <;> simp [result,t] at bad ⊢
  obtain ⟨pos,parties,diff⟩ := facts h p mem
  rw [post_exact _ _ after id a pos o.2.1 (o.1.symm ▸ diff) parties o.2.2,bad]
  exact ⟨(misdirected h p mem bad).2,_,rfl,rfl,rfl,rfl⟩

theorem credit (h : history s ns seen b xs r z) (p : Ticket P) (x : Answer) (m : (p,x) ∈ z.lines)
    (after : r (transfer s,point p) = true) :
    ∃ ps u v, account b ns p.payment.stamp ps (some p) r u ∧
      account b ns p.payment.stamp (ps ++ [(p,x)]) (some p) r v ∧
      ∀ (id : String) (a : ClaimTransfer.Account String P (instrument s p r).claim.quantity),
        ordinary s a → left s p u = some a.holderBalance →
          ∃ c, ((instrument s p r).post a (receipt s p id)).toOption = some c ∧
            left s p v = some c.holderBalance ∧ c.discharged = a.discharged + x.1.first ∧
            x.1.second = 0 := by
  obtain ⟨mem,ok⟩ := (included h p).mp ⟨x,m⟩
  obtain ⟨pos,parties,diff⟩ := facts h p mem
  obtain ⟨ps,g⟩ := rowScope h.2.2.2.2.2 p x m
  obtain ⟨u,v,before,done,i,j,l,k,amt,zero,red⟩ := g after
  refine ⟨ps,u,v,before,done,?_⟩
  intro id a o eq
  have val := Option.some.inj (l.symm.trans eq)
  rw [val] at red amt
  rw [post_exact _ _ after id a pos o.2.1 (o.1.symm ▸ diff) parties o.2.2,ok]
  refine ⟨(a.credit (amount p)).storeOld id {credited := x.1.first},?_,?_,?_,zero⟩
  · rw [amt]; rfl
  · rw [k]
    apply congrArg some
    simp only [ClaimTransfer.Account.holderBalance,ClaimTransfer.Account.storeOld,
      ClaimTransfer.Account.credit, Bool.false_eq_true,if_false] at *
    omega
  rw [amt]; rfl
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
