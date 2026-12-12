import Audit.RepeatedParagraphs

namespace Obligations.Audit.Repeated.Examples
open Consistency Composition
inductive Version where | first | second | third
open Version

/- Три разные оценки одного убытка. Каждая исключает одну из долей. -/
section Loss
open GuaranteeLossConsistency IndependentGuarantee.BeneficiaryLiability

def pockets : Version → Shares
  | first => ⟨0,1,1⟩
  | second => ⟨1,0,1⟩
  | third => ⟨1,1,0⟩

def loss (i : Version) : Assessment History Unit :=
  ⟨⟨pockets i,1,none⟩,⟨1,0⟩,⟨1,0⟩,()⟩

theorem admissible (i : Version) : model.admissible (loss i) := by
  refine ⟨?_,fun _ h => by contradiction⟩
  cases i <;> decide

private theorem fits (i : Version) (x : Shares)
    (ok : feasible (pockets i) 1 x) : Witness model (loss i) x :=
  loss_witness _ (admissible i) _ ⟨ok,fun _ h => by contradiction⟩

theorem loss_pairs : Pairwise (fun i => Witness model (loss i)) := by
  intro i j
  cases i <;> cases j <;> first
    | (refine ⟨⟨1,0,0⟩,fits _ _ ?_,fits _ _ ?_⟩ <;> unfold feasible <;> decide)
    | (refine ⟨⟨0,1,0⟩,fits _ _ ?_,fits _ _ ?_⟩ <;> unfold feasible <;> decide)
    | (refine ⟨⟨0,0,1⟩,fits _ _ ?_,fits _ _ ?_⟩ <;> unfold feasible <;> decide)

theorem loss_conflict : ¬ Together model loss := by
  rintro ⟨s,w⟩
  have b : s.bank ≤ 0 := (w first).1.1.2.1
  have p : s.principal ≤ 0 := (w second).1.1.2.2.1
  have c : s.surety ≤ 0 := (w third).1.1.2.2.2
  have total : s.bank + s.principal + s.surety = 1 := (w first).1.1.1
  omega
end Loss

section Liability
open GuaranteeResponseConsistency.Liability

def amounts : Version → Nat × Nat
  | first => (10,20)
  | second => (20,30)
  | third => (10,30)

def charge (i : Version) : Assessment Account Unit :=
  ⟨⟨(amounts i).2,0,0,some (amounts i).1,.unresolved,0⟩,⟨1,0⟩,⟨1,0⟩,()⟩

theorem allowed (i : Version) (x : Nat × Nat) :
    Witness chargeModel (charge i) x ↔
      (x.1 = (amounts i).1 ∨ x.1 = (amounts i).2) ∧ x.2 = x.1 := by
  rw [GuaranteeVariants.charge_iff]
  cases i <;> rfl

theorem charge_pairs : Pairwise (fun i => Witness chargeModel (charge i)) := by
  intro i j
  simp only [allowed]
  cases i <;> cases j <;> first
    | (refine ⟨(10,10),?_,?_⟩ <;> decide)
    | (refine ⟨(20,20),?_,?_⟩ <;> decide)
    | (refine ⟨(30,30),?_,?_⟩ <;> decide)

theorem charge_conflict : ¬ Together chargeModel charge := by
  rintro ⟨x,w⟩
  have l : x.1 = 10 ∨ x.1 = 20 := ((allowed ..).mp (w first)).1
  have m : x.1 = 20 ∨ x.1 = 30 := ((allowed ..).mp (w second)).1
  have r : x.1 = 10 ∨ x.1 = 30 := ((allowed ..).mp (w third)).1
  omega

end Liability
end Obligations.Audit.Repeated.Examples
