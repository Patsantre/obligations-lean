import Audit.BookOrderVoucherChoose
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution
variable (face : DebtId → Nat) (v : Voucher P) (docs : List (Voucher P))

def normalize : Voucher P :=
  ⟨v.ref,cells (touched v.spans) (face v.ref.key.1)⟩

theorem same_hit (ok : proper face v) (u : Nat) :
    covers (normalize face v) u ↔ covers v u := by
  constructor
  · rintro ⟨p,m,l,r⟩
    obtain ⟨i,_,a,rfl⟩ := (cell_mem ..).mp m
    dsimp at l r
    have e : i = u := by omega
    exact e ▸ (hit_iff ..).mp a
  intro h
  have bound : u < face v.ref.key.1 := by
    obtain ⟨p,m,_,r⟩ := h
    exact Nat.lt_of_lt_of_le r (ok.2.2 p m).2.1.2
  exact ⟨⟨u,u+1⟩,(cell_mem ..).mpr ⟨u,bound,(hit_iff ..).mpr h,rfl⟩,Nat.le_refl _,Nat.lt_succ_self _⟩

theorem volume_eq (xs ys : List Portion) (h : ∀ u, touched xs u = touched ys u)
    (p : Portion) : p.covered xs = p.covered ys := by
  simp only [covered_exact]
  have e : (fun u => if xs.any (·.has u) then 1 else 0) =
      (fun u => if ys.any (·.has u) then 1 else 0) := by
    funext u
    change (if touched xs u then 1 else 0) = (if touched ys u then 1 else 0)
    rw [h]
  rw [e]

theorem normalized (ok : proper face v) : proper face (normalize face v) := by
  refine ⟨ok.1,?_,?_⟩
  · rw [volume_eq _ v.spans (fun u => Bool.eq_iff_iff.mpr (by
      rw [hit_iff,hit_iff]; exact same_hit face v ok u))]
    exact ok.2.1
  intro p m
  obtain ⟨i,b,a,rfl⟩ := (cell_mem ..).mp m
  obtain ⟨q,n,l,r⟩ := (hit_iff ..).mp a
  obtain ⟨s,t⟩ := (ok.2.2 q n).2.2
  exact ⟨Nat.lt_succ_self _,⟨Nat.zero_le _,b⟩,Nat.le_trans s l,Nat.le_trans r t⟩

theorem chosen (ok : proper face v) :
    (normalize face v).spans ∈ pick (face v.ref.key.1) v.ref.credit := by
  have h := ok.2.1
  rw [covered_exact] at h
  simp only [domain,Nat.sub_zero] at h
  rw [← h]
  exact (counted (touched v.spans) _).2.1

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
