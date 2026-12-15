import Audit.BookRefundOrderAudit
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open Consistency PaymentConsistency PaymentDischargeConsistency

def atWire (s : Step) (b : Amounts) (o : Order) : Assessment History Unit :=
  ⟨⟨b,s.wire.units,o⟩,s.wire.time,s.wire.time,()⟩

def proved (s : Step) (b x : Amounts) :=
  source s = .chosen .obligations ∧
  ∃ o out, BookImpute.choose s.facts = .ok o ∧
    Composition.Witness PaymentDischargeConsistency.combined (atWire s b o) (x,out) ∧
    out (.debt .first) = (deduct b x).first ∧ out (.debt .second) = (deduct b x).second ∧
    out .unapplied + x.total = s.wire.units

theorem proof_exact (s : Step) (b x : Amounts) : proved s b x ↔ permitted s b x := by
  constructor
  · rintro ⟨h,o,_,e,w,_⟩
    exact ⟨h,o,e,w.1.1⟩
  rintro ⟨h,o,e,ok⟩
  have eligible := PaymentDirectionConsistency.feasible_of_allows ok
  obtain ⟨d,run,_,law⟩ := credit_exists o b s.wire.units eligible
  have adm : settlement.admissible (atWire s b o) :=
    ⟨by simp [atWire,Surety.Moment.before],eligible⟩
  have w := posted_witness (atWire s b o) adm d run
  cases o.shares_unique _ _ _ _ law ok
  refine ⟨h,o,_,e,w,rfl,rfl,?_⟩
  exact (Nat.add_comm _ _).trans d.accountedFor

def holds (x : Step → Amounts) : List Step → Amounts → Prop
  | [],_ => True
  | s::ss,b => proved s b (x s) ∧ holds x ss (deduct b (x s))

theorem all_steps (x : Step → Amounts) (ss : List Step) (b : Amounts) :
    holds x ss b ↔ follows x ss b := by
  induction ss generalizing b <;> simp_all [holds,follows,proof_exact]

end Obligations.Audit.BookRefundOrder
