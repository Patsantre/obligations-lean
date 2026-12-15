import Audit.BookRefundOrderHistory
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def ascending : List Step → Bool
  | [] => true
  | s::ss => ss.all (fun u => s.wire.time.before u.wire.time) && ascending ss

def applicableTo (cut : Moment) (c d : Case) (s : Step) :=
  s.wire.sender = c.t.recipient ∧ s.wire.sender = d.t.recipient ∧
  s.wire.receiver = c.t.payer ∧ s.wire.receiver = d.t.payer ∧
  c.t.time.before s.wire.time = true ∧ d.t.time.before s.wire.time = true ∧
  cut.before s.wire.time = false ∧ 0 < s.wire.units

instance (cut : Moment) (c d : Case) (s : Step) : Decidable (applicableTo cut c d s) := by
  unfold applicableTo; infer_instance

variable (cut seen : Moment) (os : Sources) (ss : List Step) (c d : Case)

def agreed := backed cut seen os [c,d] (wiresOf ss) ∧ ascending ss = true ∧
  (∀ s ∈ ss, applicableTo cut c d s) ∧ follows (pairAt cut c d) ss (initial c d)

def verifyPair :=
  audit cut seen os [c,d] (wiresOf ss) && ascending ss &&
  ss.all (fun s => decide (applicableTo cut c d s)) &&
  replay (pairAt cut c d) ss (initial c d)

theorem exact_pair : verifyPair cut seen os ss c d = true ↔ agreed cut seen os ss c d := by
  simp only [verifyPair,agreed,Bool.and_eq_true,audit_exact,List.all_eq_true,
    decide_eq_true_eq,replay_exact,and_assoc]

theorem local_total (cs : List Case) (ok : backed cut seen os cs (wiresOf ss)) (m : c ∈ cs) :
    c.remaining + BookApportion.sum (usage (actual cut c)) (numbers (wiresOf ss)) = c.p.portion := by
  obtain ⟨h,links⟩ := ok.2.2.1 c m
  have eq := (actual_exact cut seen os c h).2.2
  rw [itemized _ _ ok.2.1]
  · omega
  intro r hit
  obtain ⟨w,inWs,p⟩ := links r hit
  exact List.mem_map.mpr ⟨w,inWs,p.1.symm⟩

theorem balances (h : agreed cut seen os ss c d) :
    compute ss (initial c d) = .ok (finalPair c d) := by
  have a := local_total cut seen os ss c _ h.1 (.head _)
  have b := local_total cut seen os ss d _ h.1 (.tail _ (.head _))
  obtain ⟨u,v⟩ := sum_component (pairAt cut c d) ss (initial c d)
    (usage (actual cut c)) (usage (actual cut d)) (fun _ => rfl) h.2.2.2
  change _ = c.p.portion at u
  change _ = d.p.portion at v
  rw [run _ _ _ h.2.2.2]
  congr 1
  generalize finish _ _ _ = z at u v ⊢
  cases z
  simp only [finalPair,Amounts.mk.injEq] at *
  omega

theorem unique_pair (a b : Case) (same : initial c d = initial a b)
    (h : agreed cut seen os ss c d) (g : agreed cut seen os ss a b) :
    finalPair c d = finalPair a b ∧
    ∀ s ∈ ss, pairAt cut c d s = pairAt cut a b s := by
  have e := balances _ _ _ _ _ _ h
  have f := h.2.2.2
  rw [same] at e f
  exact ⟨Except.ok.inj (e.symm.trans (balances _ _ _ _ _ _ g)),per_step _ _ _ _ f g.2.2.2⟩

end Obligations.Audit.BookRefundOrder
