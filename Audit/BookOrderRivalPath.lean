import Audit.BookOrderRivalJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Report P)
variable (paths : I → DebtPath P)
local notation "keysAt" => keyOf vs (reference ∘ vs)

variable (c : Case P) (v : BookFill.Review P) (out : Report P) (path : DebtPath P)
def connected :=
  pathLink path c.payment c.split c.deal c.day c.cut c.facts v

def boundary :=
  c.cut = path.opening ∧ path.id = c.payment.opening.loan.id ∧
  path.debtor = c.payment.opening.loan.debtor ∧ path.holder = c.deal.buyer ∧
  path.change.journal.all (fun e => e.id != c.facts.receipt && e.id != v.receipt) = true ∧
  (path.estate.payments ++ path.estate.other).all
    (fun e => e.id != c.facts.receipt && e.id != v.receipt) = true ∧ out.left = path.amount

def continues := @decide (boundary c v out path) (by unfold boundary; infer_instance)

theorem path_exact (h : reconciled c v out) :
    continues c v out path = true ↔ connected c v path := by
  obtain ⟨_,_,_,x,pos,ok,eq⟩ := h
  obtain ⟨first,_,_,_,right,debtor,holder,_,_,amount,_⟩ := ok
  have left : x.assigned = out.left := congrArg Report.left eq
  rw [first] at holder amount
  change reviewed c.payment c.split c.deal c.day c.cut c.facts v = .ok (some x) at pos
  simp only [continues,decide_eq_true_eq,boundary,connected,pathLink,pos,
    Except.ok.injEq,Option.some.injEq]
  constructor
  · rintro ⟨a,b,d,f,k,l,n⟩
    exact ⟨a,b,d,f,k,l,x,rfl,right.trans b.symm,debtor.trans d.symm,
      holder.trans (congrArg some f.symm),left.trans n,amount⟩
  rintro ⟨a,b,d,f,k,l,y,e,_,_,_,n,_⟩
  subst y
  exact ⟨a,b,d,f,k,l,left.symm.trans n⟩

theorem conservation (h : reconciled c v out) (ok : PathOK path) (link : connected c v path) :
    out.discharged + path.running.credited.foldr (fun row total => row.2 + total) 0 +
      (estateInput path).ledger.debt.claim.quantity = out.risk.earlier.units := by
  obtain ⟨_,_,_,x,pos,ag,eq⟩ := h
  obtain ⟨y,read,sum⟩ := path_balance path c.payment c.split c.deal c.day c.cut c.facts v ok link
  have same := Option.some.inj (Except.ok.inj (pos.symm.trans read))
  subst y
  rw [← show x.discharged = out.discharged from congrArg Report.discharged eq,ag.1]
  exact sum
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
