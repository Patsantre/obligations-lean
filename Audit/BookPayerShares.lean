import Audit.BookPayerMethods
import Audit.PerformanceCostConsistency
namespace Obligations.Audit.BookPayer
open Consistency Composition

open PaymentComponents ThirdPartyPayment ThirdPartyConsistency SubstitutePerformance

/-- Отдельная реконструкция на случай одинакового покрытия всех частей долга. -/
def moved (d : Debt) (paid : Nat) (p : Priority) : Debt :=
  let a := (d.settle paid p).remaining
  ⟨d.costs-a.costs,d.useInterest-a.useInterest,d.principal-a.principal,d.delayInterest-a.delayInterest⟩

variable (d : Debt) (paid : Nat) (p : Priority)
local notation "M" => moved d paid p

theorem each (c : OrdinaryPart) :
    (M).amount c = min (d.amount c) (paid - PerformanceCostConsistency.earlier d p c) := by
  have eq := PerformanceCostConsistency.component_balance d paid p c
  cases c <;> simp only [moved,Debt.amount] at * <;> omega

theorem moved_exact :
    (d.settle paid p).remaining.total + (M).total = d.total ∧
    (M).total = min d.total paid ∧ (M).total + (d.settle paid p).unapplied = paid := by
  have h (c : OrdinaryPart) := PerformanceCostConsistency.component_balance d paid p c
  have one := h .costs
  have two := h .useInterest
  have three := h .principal
  have le (x y z : Nat) (eq : x = y - z) : x ≤ y := by omega
  have a := le _ _ _ one
  have b := le _ _ _ two
  have c := le _ _ _ three
  have e := le _ _ _ (lastInLine d paid p).1
  clear h one two three
  have eq : (d.settle paid p).remaining.total + (M).total = d.total := by
    simp only [moved,Debt.total,Debt.amount] at *
    omega
  have sum := settlementConserves d paid p
  have last := (lastInLine d paid p).2
  omega

def shares (b : SarbashBasis) : PrincipalShares :=
  ⟨(d.settle paid p).remaining.principal,acquired b d.principal (d.settle paid p).remaining.principal⟩

theorem principal_moved (b : SarbashBasis) :
    (shares d paid p b).performer =
      match b with
      | .independentUncompensatedInterest => (M).principal
      | _ => 0 := by cases b <;> rfl

def covered : PrincipalShares := ⟨(d.settle paid p).remaining.total,(M).total⟩

theorem priority (fund : Nat) (x : Recovery) :
    (covered d paid p).recover fund = x ↔
      x.toOriginal ≤ (d.settle paid p).remaining.total ∧ x.toPerformer ≤ (M).total ∧
      x.toOriginal + x.toPerformer = min d.total fund ∧
      x.toOriginal + x.toPerformer + x.unused = fund ∧
      (0 < x.toPerformer → x.toOriginal = (d.settle paid p).remaining.total) := by
  have eq := (moved_exact d paid p).1
  cases x
  simp only [covered,PrincipalShares.recover,Recovery.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    omega
  · rintro ⟨a,b,c,h,u⟩
    constructor
    · omega
    constructor <;> omega


private theorem compareFunds (a b x y k : Nat) (hx : x ≤ a) (hy : y ≤ b) :
    (PrincipalShares.mk a b).recover k = (PrincipalShares.mk x y).recover k ↔
      (k ≤ x ∨ a = x) ∧ (k ≤ x+y ∨ b = y) := by
  simp only [PrincipalShares.recover,Recovery.mk.injEq]
  by_cases same : min a k = min x k
  · rw [same]
    have first : k ≤ x ∨ a = x := by omega
    rw [and_iff_right first]
    generalize hm : min x k = m at *
    clear same
    have eq : min b (k-m) = min y (k-m) ↔ k ≤ x+y ∨ b = y := by omega
    rw [← eq]
    exact ⟨fun h => h.2.1,fun e => ⟨rfl,e,by rw [e]⟩⟩
  have neg : ¬ (k ≤ x ∨ a = x) := by omega
  simp [same,neg]

theorem principal_only (fund : Nat) :
    ((covered d paid p).recover fund) =
        ((shares d paid p .independentUncompensatedInterest).recover fund) ↔
      (fund ≤ (d.settle paid p).remaining.principal ∨ (d.settle paid p).remaining.total = (d.settle paid p).remaining.principal) ∧
      (fund ≤ (d.settle paid p).remaining.principal + (M).principal ∨ (M).total = (M).principal) := by
  have le (x : Debt) : x.principal ≤ x.total := by unfold Debt.total; omega
  exact compareFunds _ _ _ _ fund (le (d.settle paid p).remaining) (le (M))

end Obligations.Audit.BookPayer
