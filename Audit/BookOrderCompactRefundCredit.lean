import Audit.BookOrderCompactRefundDeposit
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Refunds
open SubstitutePerformance
variable {v : Deposit.Venue} {day : Nat} (cash : BookLodging.Cash v day)
  (d : DebtId) (lo : Nat)


theorem amount_uniform (a : State) (t : Moment) (p : Portion) (fact : Prop)
    (same : ∀ i, p.lo ≤ i → i < p.hi → (a d t i ↔ fact)) :
    amount a d t p = @ite Nat fact (Classical.propDecidable _) (p.hi - p.lo) 0 := by
  unfold amount
  generalize e : p.hi - p.lo = n
  have bound : n ≤ p.hi - p.lo := Nat.le_of_eq e.symm
  clear e
  induction n with
  | zero => simp [unitSum]
  | succ n ih =>
    rw [unitSum,ih (by omega)]
    have eq := same (p.lo+n) (by omega) (by omega)
    by_cases h : fact
    · simp [eq,h]
    simp [eq,h]

theorem cashAmount (n : Nat) :
    amount (depositState cash d lo) d ⟨n,1⟩ (partOf cash lo) = cash.credited n := by
  have e := amount_uniform d (depositState cash d lo) ⟨n,1⟩ (partOf cash lo)
    (cash.outcome.creditVisible n = true) (fun i a b =>
      ⟨fun h => (creditDay cash n).mp h.2.2.2,fun h => ⟨rfl,a,b,(creditDay cash n).mpr h⟩⟩)
  rw [e,Deposit.Entry.credited]
  by_cases h : cash.outcome.creditVisible n = true <;> simp [h,partOf] <;> omega

theorem forcedAmount (rs : List Refund) (ok : sound rs) (a : State)
    (inc : continues rs a) (proof : applies rs a)
    (r : Nat) (m : refundAt cash d lo r ∈ rs)
    (ord : day ≤ r) (refund : cash.outcome = .lawfullyReturned r ord)
    (n : Nat) (left : day ≤ n) (right : n ≤ r) :
    amount a d ⟨n,1⟩ (partOf cash lo) = cash.credited n := by
  rw [← cashAmount cash d lo n]
  have same (i : Nat) (l : lo ≤ i) (h : i < lo + cash.principal) :
      a d ⟨n,1⟩ i ↔ activeAt cash ⟨n,1⟩ := by
    have low : (Moment.mk n 1).before ⟨day,0⟩ = false := by simp [Moment.before]; omega
    have high : (Moment.mk r 1).before ⟨n,1⟩ = false := by simp [Moment.before]; omega
    simp only [activeAt,refund,low,true_and]
    exact returned rs ok a inc proof _ m i ⟨rfl,l,h⟩ _ low high
  exact (amount_uniform d a ⟨n,1⟩ (partOf cash lo) _ same).trans
    (amount_uniform d (depositState cash d lo) ⟨n,1⟩ (partOf cash lo) (activeAt cash ⟨n,1⟩) (fun i l h =>
      ⟨fun k => k.2.2.2,fun k => ⟨rfl,l,h,k⟩⟩)).symm

end Refunds
end History
end Obligations.Audit.FiniteConsistency
