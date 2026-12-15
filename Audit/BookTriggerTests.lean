import Audit.BookTriggerTable
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

def rejected : Trigger := ⟨some 11,some ⟨20,none⟩⟩
def laterRecord : AbsenceFinding := ⟨23,15,by decide⟩

theorem revision :
    result [rejected] [laterRecord] 19 15 = .failed ∧
    result [rejected] [laterRecord] 20 15 = .evidenceMissing ∧
    result [rejected] [laterRecord] 23 15 = .met 15 ∧
    result [rejected,⟨some 13,none⟩] [laterRecord] 23 15 = .failed := by decide

theorem incompatible :
    possible [] [⟨20,15,.met 15⟩] ∧ possible [] [⟨23,14,.evidenceMissing⟩] ∧
    ¬ possible [] [⟨20,15,.met 15⟩,⟨23,14,.evidenceMissing⟩] := by
  simp only [← check_iff]
  decide

def lease : Agreement Nat Unit := ⟨"lease",0,1,.both,fun _ => {clause := true,noticeDays := 2}⟩
def delivered (d : Nat) : Notice lease := ⟨(),.received d,true,false⟩

theorem later_proof :
    exercised lease (delivered 21) [rejected] [laterRecord] 15 23 23 ∧
    ¬ evidencedAtDelivery lease (delivered 21) [rejected] [laterRecord] 15 23 23 := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,d,h,e⟩
  have t : 21 = d := Option.some.inj h
  subst d
  exact (by decide : result [rejected] [laterRecord] 21 15 ≠ .met 15) e

theorem award :
    exerciseDay (.occurrence ⟨some 6,none⟩) lease (delivered 5) 10 = .ok none ∧
    exerciseDay (.occurrence ⟨some 6,none⟩) lease (delivered 6) 7 = .ok none ∧
    exerciseDay (.occurrence ⟨some 6,none⟩) lease (delivered 6) 8 = .ok (some 8) :=
  ⟨rfl,rfl,rfl⟩

theorem musician :
    let c : Concert Nat := ⟨0,1,100,20⟩
    c.compellable 100 = none ∧ c.bonusWithBasis true 20 = 20 ∧
      c.bonusWithBasis true 25 = 20 ∧ c.bonusWithBasis false 20 = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookTrigger
