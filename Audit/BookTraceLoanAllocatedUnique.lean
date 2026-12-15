import Audit.BookTraceLoanAllocatedPair
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Allocated
variable (f : Desk.Form Party Bank) (c : Contract)

def preciseResult (n : Nat) := ∃ x, sourced f c .afterLast x ∧
  minimum x.query = n ∧ maximum x.query = n ∧ x.result.confirmed = n ∧ x.result.undecided = 0

theorem cert (n : Nat)
    (e : Timing.project .afterLast c = c) (d : c.actions.all (Timing.dated c) = true)
    (h : ∃ o, extract f c = .ok o ∧ o.result.confirmed = n ∧ o.result.undecided = 0)
    (q : (ask f c).map (fun x => (minimum x,maximum x)) = some (n,n)) :
    preciseResult f c n := by
  obtain ⟨o,t,firm,extra⟩ := h
  cases u : ask f c with
  | none => rw [u] at q; contradiction
  | some x =>
    rw [u] at q
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at q
    refine ⟨⟨x,o.result⟩,?_,q.1,q.2,firm,extra⟩
    unfold sourced
    rw [e]
    exact ⟨by rw [Timing.supported,t]; exact d,⟨o,t,rfl⟩,u⟩

theorem exact_family {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
    (atFile : J → I) (cs : J → Contract) (C : (I → Cash → Nat) → Prop)
    (base : reconstructed fs held sarbash) (money : C (totals fs))
    (n : J → Nat) (ok : ∀ j, preciseResult (fs (atFile j)) (cs j) (n j)) :
    uniform fs held atFile cs .afterLast C := by
  let rows := fun j => (ok j).choose
  have source j : sourced (fs (atFile j)) (cs j) .afterLast (rows j) := (ok j).choose_spec.1
  refine ⟨rows,source,(joint_exact _ _ _ _ _ _ _ _ (fun j => ask_valid _ _ _ (source j).2.2)).mpr
    ⟨base,money,?_⟩⟩
  intro i j _ same
  have e (k) : minimum (rows k).query = n k ∧ maximum (rows k).query = n k ∧
      (rows k).result.confirmed = n k ∧ (rows k).result.undecided = 0 := (ok k).choose_spec.2
  have eq := (e i).1.symm.trans ((congrArg minimum same).trans (e j).1)
  simp only [floorAt,ceilingAt,(e i).1,(e i).2.2.1,(e j).2.1,(e j).2.2.1,(e j).2.2.2,eq]
  omega

end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
