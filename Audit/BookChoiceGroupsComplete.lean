import Audit.BookChoiceGroupsBuyer
import Audit.BookRemedyRegisterComplete
namespace Obligations.Audit.BookChoiceGroups
open BookRemedies ChoiceOfPerformance
open BookRemedyRegister (exampleFile)
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def twoOfFive : Menu := ⟨5,2,by decide,by decide⟩
def splitPower : Grants := [(.contract,.creditor),(.statute,.thirdParty)]
def matching : Mail := [⟨.creditor,[0,3],true⟩,⟨.thirdParty,[3,0],true⟩]
def rival : Mail := [⟨.debtor,[0,3],true⟩,⟨.debtor,[1,4],true⟩]
def bad : Mail := [⟨.debtor,[1,1],true⟩,⟨.debtor,[1,5],true⟩,⟨.debtor,[0,1,2],true⟩,
  ⟨.debtor,[1,2],false⟩,⟨.thirdParty,[3,4],true⟩]
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Robust" => stable part objected intact yes seq 15 (exampleFile 6)
local notation "Strict" => authorized part objected intact yes seq 15 (exampleFile 6)
def Bill : Account := ⟨true,some 5,6⟩

theorem same105 : Robust (some [3,0]) Bill twoOfFive matching splitPower ∧
    ¬ ∃ g, Strict g Bill twoOfFive matching splitPower := by
  constructor
  · rw [← every105];decide
  rw [← conflict105 part objected intact yes seq 15 (exampleFile 6) Bill twoOfFive matching splitPower (by decide)]
  rw [← unresolved];decide

theorem rival105 : Strict (some [3,0]) Bill twoOfFive rival [] ∧
    Strict (some [4,1]) Bill twoOfFive rival [] ∧ ¬ Robust (some [3,0]) Bill twoOfFive rival [] := by
  simp only [← strict105,← every105]
  decide

theorem default105 : Robust none Bill twoOfFive bad [] ∧
    Strict (some [1]) Bill single [⟨.debtor,[1],true⟩] [] := by
  simp only [← strict105,← every105]
  decide

end Obligations.Audit.BookChoiceGroups
