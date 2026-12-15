import Audit.BookSynallagmaTable
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

def sale : Exchange Nat Nat := ⟨0,1,4,10,by decide,by decide,id,id⟩
def rules (policy : Scope) : Terms :=
  {deadline := fun _ => .agreed (.fixed ⟨1,1,by decide⟩)
   scope := fun _ _ => policy}

def partialSale : Journal := [⟨.provider,1,2⟩]
def cured : Journal := partialSale ++ [⟨.provider,3,2⟩]

theorem scope_test :
    protection sale (rules .proportional) partialSale .customer .suspend none 2 = .ok ⟨20,.unnecessary⟩ ∧
    protection sale (rules .untilFull) partialSale .customer .suspend none 2 = .ok ⟨40,.unnecessary⟩ ∧
    protection sale (rules (.restricted 5)) partialSale .customer .suspend none 2 = .ok ⟨5,.unnecessary⟩ ∧
    protection sale (rules .excluded) partialSale .customer .suspend none 2 = .ok ⟨0,.unnecessary⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem subsequent_performance :
    exercised sale (rules .proportional) cured .customer .suspend none (.received 2) 20 3 = .ok 0 ∧
    exercised sale (rules .proportional) cured .customer .refuse none (.received 2) 20 3 = .ok 20 ∧
    exercised sale (rules .proportional) partialSale .customer .suspend none (.received 2) 21 3 =
      .error .excessiveDeclaration :=
  ⟨rfl,rfl,rfl⟩

theorem fractional_unit :
    let j := partialSale ++ [⟨.customer,1,24⟩]
    suit sale (rules .proportional) j .provider 1 2 = .ok .ownPerformanceMissing ∧
    suit sale (rules .proportional) j .customer 1 2 = .ok .ownPerformanceMissing ∧
    protection sale (rules .proportional) j .provider .suspend none 2 = .error .indivisibleRemainder :=
  ⟨rfl,rfl,rfl⟩

theorem replacement :
    refuses 100 (by decide) (.agreed (.daysAfterDate 10 3 (by decide))) {} 5 6 (by decide) 7 = .ok 100 ∧
    refuses 100 (by decide) (.agreed (.afterEvent ⟨some 10,none⟩ (.calendarDays 3 (by decide))))
      {} 5 6 (by decide) 7 = .ok 0 := ⟨rfl,rfl⟩

theorem prepayment :
    suit sale (rules .proportional) [] .provider 40 2 = .ok .ownPerformanceMissing ∧
    pass sale (rules .proportional) [⟨.provider,2,4⟩] 2 .provider 40 ∧
    lossClaim sale .provider .lawfulExerciseAlone = none :=
  ⟨rfl,rfl,rfl⟩

def refusedHalf : Declaration := ⟨.refuse,.received 2,20,none⟩

theorem contradictory_receipt :
    pass sale (rules .proportional) cured 3 .provider 20 (some refusedHalf) ∧
    ¬ checked sale (rules .proportional) cured 3 refusedHalf 20 ∧
    compatibleCut sale partialSale 3 20 := by
  refine ⟨rfl,?_,by unfold compatibleCut; decide⟩
  intro h
  have bad := h.2 20 rfl rfl
  exact (by unfold compatibleCut; decide : ¬ compatibleCut sale cured 3 20) bad

end Obligations.Audit.BookSynallagma
