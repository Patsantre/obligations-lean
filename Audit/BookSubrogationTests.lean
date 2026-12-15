import Audit.BookSubrogationTable
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookFill.ChargeTests (loan)

theorem priority_example :
    (Balances.mk 5 5).distribute 6 = .ok ⟨5,1,0,⟨0,4⟩⟩ ∧
    (Balances.mk 5 5).distribute 6 (.agreed 3) = .ok ⟨3,3,0,⟨2,2⟩⟩ ∧
    junior ⟨5,5⟩ 6 2 = 3 := ⟨rfl,rfl,rfl⟩

theorem heir_example :
    (Heir.mk "наследник" 40 0).available 50 = 40 ∧
    50 - (Heir.mk "наследник" 40 0).available 50 = 10 := by decide

def bad : Case := ⟨160,[⟨1,80⟩],3,0,0,0,80,0,80⟩
def good := {bad with returns := [⟨3,80⟩]}

theorem early_repayment :
    (file BookAccessory.base bad).unreimbursed 3 = (file BookAccessory.base good).unreimbursed 3 ∧
    ¬ timely (file BookAccessory.base bad) ∧ timely (file BookAccessory.base good) := by
  simp only [prefix_iff]; decide

def mixed : RecoveryFile String String :=
  {loan with
    loan := ⟨"поставка","Д","К",0,3600,[⟨1,3600⟩],by decide,[]⟩
    journal := [⟨"поставка",2,.principal,3600,some "поручительство"⟩,
                         ⟨"поставка",2,.interest,50,some "поручительство"⟩]}

theorem interest_in_base :
    mixed.paid 2 = 3650 ∧
    mixed.additional 3 (.interestOnPayment 2 (fun _ => (.common,some 1000)) .exact 0) = .ok 1 ∧
    mixed.handover 3 3600 0 true =
      .ok (some ⟨"К","П",.perform (.provideDocuments "поставка" 50)⟩,
           some ⟨"К","П",.perform (.handOverSecurityRights "поставка" 3650)⟩) :=
  ⟨rfl,rfl,rfl⟩

theorem cannot_duplicate : ¬ shared 70 80 50 20 30 ∧ shared 70 80 50 20 80 := by
  rw [shared_iff,shared_iff]; omega

end Obligations.Audit.BookSubrogation
