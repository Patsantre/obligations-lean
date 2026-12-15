import Audit.BatchMixedPayments

namespace Obligations.Audit.BatchTitle
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchHandovers
open ClaimTransferConsistency (credited sumFor)
open ThirdPartyReceipt (effective)
variable {P Q R : Type} [DecidableEq P]
variable (c : Cash P Q R) (ns : Notices P) (b : Ledger P) (r : Answer)
variable (o : ThirdPartyClaims.Outcome P Unit)

/-- Два направления последующего платежа. true относится к оставшейся
у продавца части. Проверка проводится на том же счёте перехода. -/
def closed :=
  let v := c.history.toFile
  let h := o.money.third.acquiredPrincipal
  let s := o.money.third.sellerPrincipal
  (effective v).day = (event c).stamp.day ∧
  s + h + (r.1.first - h) = (balances c).first ∧ h ≤ r.1.first ∧
  (0 < h → ∃ a, (ThirdPartyTitle.ledger v).atTime (effective v) = .ok a ∧
    a.finding = .passed ∧ a.holder = c.history.payment.payer ∧
    a.holderBalance = h ∧ a.retained = s ∧
    ∀ xs, let z := credited a xs
          let x := sumFor false xs
          let y := sumFor true xs
          z.holder = c.history.payment.payer ∧ z.holderBalance = h - x ∧
          z.retained = s - y ∧ z.discharged = min x h + min y s ∧
          z.discharged + z.otherUnapplied = x + y ∧
          z.holderBalance + z.retained + z.discharged = (balances c).first)

private theorem share_balance {n : Nat} (a : ClaimTransfer.Account String P n) :
    a.holderBalance + a.retained + a.discharged = n := by
  rw [ClaimTransfer.Account.holderBalance,Nat.sub_add_cancel a.withinRemaining,a.balanced]

private theorem payments {h s x y z u n : Nat} (start : h + s = n)
    (last : h - x + (s - y) + z = n) (over : u = (x - h) + (y - s)) :
    z = min x h + min y s ∧ z + u = x + y := by omega

theorem close (validity : valid c) (alignedBook : aligned c ns b)
    (ok : accepted ns b (event c) r) (w : report c ns b r o) : closed c r o := by
  obtain ⟨debt,_,yes,no⟩ := principal c ns b r o alignedBook ok w
  have cap : o.money.third.acquiredPrincipal ≤ r.1.first := by
    by_cases h : c.history.basis = .independentUncompensatedInterest
    · exact Nat.le_of_eq (yes h)
    · rw [no h]; exact Nat.zero_le _
  refine ⟨?_,by omega,cap,?_⟩
  · unfold effective
    rw [validity.2.2.2.1]
    rfl
  intro pos
  have eq : o.money.third.acquiredPrincipal = r.1.first := by
    apply yes
    exact Classical.byContradiction (fun h => (Nat.ne_of_gt pos) (no h))
  have link := ThirdPartyTitle.compatible c.history (event c).stamp o w.1
  rcases link with ⟨zero,_⟩ | ⟨_,_,a,run,passed,holder,share,kept,dis,history⟩
  · omega
  refine ⟨a,run,passed,holder,share,kept,?_⟩
  intro xs
  obtain ⟨left,right,over⟩ := history xs
  have same := (ClaimTransferConsistency.credit_history a xs).2.2.2.trans holder
  have init := share_balance a
  rw [share,kept,dis,Nat.add_zero] at init
  have final := (share_balance (credited a xs)).trans init.symm
  have total : o.money.third.acquiredPrincipal + o.money.third.sellerPrincipal =
      (balances c).first := by rw [eq,Nat.add_comm,debt]
  rw [total] at final
  refine ⟨same,left,right,?_,?_,final⟩ <;>
    rw [left,right] at final
  · exact (payments total final over).1
  · exact (payments total final over).2
end Obligations.Audit.BatchTitle
