import Audit.BookRefundOrderWitness
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable (cut seen : Moment) (os : Sources) (ss : List Step) (c d : Case)

def selected (a b : File) :=
  (solve cut seen os (wiresOf ss) [a,b]).filter fun
    | [u,v] => verifyPair cut seen os ss u v
    | _ => false

theorem selection (a b : File) :
    [c,d] ∈ selected cut seen os ss a b ↔
      represents a c ∧ represents b d ∧ agreed cut seen os ss c d := by
  rw [selected,List.mem_filter,solve_exact]
  change ((_ ∧ _) ∧ verifyPair cut seen os ss c d = true) ↔ _
  rw [exact_pair]
  simp only [aligned,and_true]
  exact ⟨fun ⟨⟨⟨x,y⟩,_⟩,z⟩ => ⟨x,y,z⟩,fun ⟨x,y,z⟩ => ⟨⟨⟨x,y⟩,z.1⟩,z⟩⟩

theorem determined (a b : File) (h : [c,d] ∈ selected cut seen os ss a b) :
    compute ss ⟨a.p.portion,b.p.portion⟩ = .ok (finalPair c d) := by
  obtain ⟨u,v,w⟩ := (selection ..).mp h
  rw [← u.2.1,← v.2.1]
  exact balances _ _ _ _ _ _ w

theorem unique_selected (a b : File) (f g : Case)
    (h : [c,d] ∈ selected cut seen os ss a b) (k : [f,g] ∈ selected cut seen os ss a b) :
    finalPair c d = finalPair f g ∧ ∀ s ∈ ss, pairAt cut c d s = pairAt cut f g s := by
  obtain ⟨u,v,w⟩ := (selection ..).mp h
  obtain ⟨i,j,r⟩ := (selection ..).mp k
  exact unique_pair _ _ _ _ _ _ _ _ (by rw [initial,initial,u.2.1,v.2.1,i.2.1,j.2.1]) w r

end Obligations.Audit.BookRefundOrder
