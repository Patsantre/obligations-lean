import Audit.BookQueuePeriodsCap
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open PerformanceCostConsistency (earlier component_balance)

def debt (c n : Nat) : Debt := ⟨c,0,n,0⟩

theorem prior (c n : Nat) (o : Priority) :
    earlier (debt c n) o .principal = 0 ∨ earlier (debt c n) o .principal = c := by
  obtain ⟨i,j,k,x,u,v⟩ := o
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals simp [earlier,debt,Debt.amount]

theorem changes (c n p : Nat) (o : Priority) :
    ((debt c n).settle p o).remaining.principal < ((debt c n).settle p).remaining.principal ↔
    earlier (debt c n) o .principal = 0 ∧ 0 < c ∧ 0 < n ∧ 0 < p ∧ p < c+n := by
  have eq : ((debt c n).settle p o).remaining.principal =
      n - (p - earlier (debt c n) o .principal) := component_balance _ _ _ .principal
  rw [eq,statutoryPrincipal]
  change n - (p - earlier (debt c n) o .principal) < n - (p - (c+0)) ↔ _
  have := prior c n o
  omega

theorem unused (c n p : Nat) (o : Priority) (le : p ≤ c+n) :
    ((debt c n).settle p o).unapplied = 0 := by
  obtain ⟨i,j,k,x,u,v⟩ := o
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals simp [debt,Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount] <;> omega

theorem partsExact (c n p : Nat) (o : Priority) (le : p ≤ c+n) :
    let r := ((debt c n).settle p o).remaining
    r.total + p = c+n ∧ r.principal ≤ n - (p-c) ∧
    (r.principal ≠ n - (p-c) ↔ earlier (debt c n) o .principal = 0 ∧
      0 < c ∧ 0 < n ∧ 0 < p ∧ p < c+n) := by
  have e := settlementConserves (debt c n) p o
  rw [unused c n p o le,Nat.add_zero] at e
  have b := (BookQueue.boundaries (debt c n) p o).2
  have t := changes c n p o
  have z : ((debt c n).settle p).remaining.principal = n - (p-c) := by
    rw [statutoryPrincipal];rfl
  rw [z] at b t
  exact ⟨e,b,by rw [← t];omega⟩

end Obligations.Audit.BookQueuePeriods
