import Audit.BookQueueTable
namespace Obligations.Audit.BookQueue
open PaymentComponents CourtInterestSettlement

open PerformanceCostConsistency

def firstPrincipal : Priority := ⟨.principal,.costs,.useInterest,by decide⟩

theorem boundaries (d : Debt) (paid : Nat) (o : Priority) :
    (d.settle paid firstPrincipal).remaining.principal ≤ (d.settle paid o).remaining.principal ∧
    (d.settle paid o).remaining.principal ≤ (d.settle paid statutory).remaining.principal := by
  have eq (p : Priority) : (d.settle paid p).remaining.principal =
      d.principal - (paid - earlier d p .principal) := component_balance d paid p .principal
  rw [eq,eq,statutoryPrincipal]
  have low : earlier d firstPrincipal .principal = 0 := rfl
  have high : earlier d o .principal ≤ d.costs+d.useInterest := by
    obtain ⟨i,j,k,x,u,v⟩ := o
    cases i <;> cases j <;> cases k <;> try contradiction
    all_goals simp [earlier,Debt.amount] <;> omega
  omega

theorem judgment (o : Priority) :
    let d : Debt := ⟨200,300,500,0⟩
    d.settle 600 (priority none) = ⟨⟨0,0,400,0⟩,0⟩ ∧
    d.settle 600 (priority (some firstPrincipal)) = ⟨⟨100,300,0,0⟩,0⟩ ∧
    ((d.settle 600 o).remaining.principal = 400 ↔ o.third = .principal) ∧
    ((d.settle 600 o).remaining.principal = 0 ↔ o.first = .principal) := by
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨i,j,k,x,u,v⟩ := o
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals simp [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount]

def closing : Opening := ⟨⟨0,0,2000,0⟩,rfl,⟨7,16,7⟩⟩

theorem ambiguity :
    journal statutory closing [1000,1001] ⟨⟨0,0,0,0⟩,⟨6,16,7⟩,0⟩ ∧
    journal statutory closing [1000,1001] ⟨⟨0,0,0,0⟩,⟨7,15,7⟩,0⟩ ∧
    journal statutory closing [1000,1001] ⟨⟨0,0,0,0⟩,⟨7,16,6⟩,0⟩ := by
  simp only [journal_iff,posts,residual]
  decide

end Obligations.Audit.BookQueue
