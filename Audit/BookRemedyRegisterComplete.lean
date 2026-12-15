import Audit.BookRemedyRegisterDecision
namespace Obligations.Audit.BookRemedyRegister
open BookRemedies
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def exampleFile (paid : Nat) : File := ⟨true,.debtor,.perform .redo,true,11,paid⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Accept" => feasible part objected intact yes seq
local notation "Together" => common part objected intact yes seq

theorem unknown105 :
    Accept 15 (exampleFile 6) (some .repairFree) ⟨true,some 5,6⟩ [] [notice₁,notice₂] [] ∧
    Accept 15 (exampleFile 6) (some .reducePrice) ⟨true,some 5,6⟩ [] [notice₁,notice₂] [] ∧
    ¬ ∃ g, Together 15 (exampleFile 6) g ⟨true,some 5,6⟩ [] [notice₁,notice₂] [] := by
  simp only [← some105,← every105]
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨_|g,h⟩
  · revert h;decide
  cases g <;> revert h <;> decide

theorem fixed105 :
    Together 15 (exampleFile 6) (some .repairFree) ⟨true,some 5,6⟩ [notice₁] [notice₁,notice₂] [] ∧
    ¬ Accept 15 (exampleFile 6) (some .reducePrice) ⟨true,some 5,6⟩ [notice₁] [notice₁,notice₂] [] ∧
    Together 0 (exampleFile 15) (some .reducePrice) ⟨true,some 0,11⟩ [] [] [notice₂] ∧
    ¬ Accept 0 (exampleFile 15) (some .reducePrice) ⟨true,some 0,15⟩ [] [] [notice₂] := by
  simp only [← some105,← every105]
  decide

theorem absence105 :
    Together 30 (exampleFile 0) none ⟨true,some 11,0⟩ []
      [⟨.creditor,.deliver,true⟩,⟨.debtor,.repairFree,true⟩,⟨.creditor,.reducePrice,false⟩] [] ∧
    ¬ Accept 31 (exampleFile 0) none ⟨true,some 11,0⟩ [] [] [] ∧
    ¬ Accept (-1) (exampleFile 0) none ⟨true,some 11,0⟩ [] [] [] := by
  simp only [← some105,← every105]
  decide

theorem noDoubleRecovery (ns : Mail) (delta : Int) (f : File) (g : Option Goods) (a : Account)
    (h : archive ns part objected intact yes seq delta f g a) (accepted : a.accept = true) :
    a.credited + a.lossDue.getD 0 = f.loss ∧ (a.lossDue = some 0 ↔ f.loss ≤ f.paid) := by
  obtain ⟨_,_,_,rfl⟩ := (exact105 ..).mp h
  have use := (account_exact f).mp accepted
  exact ⟨(conserved f use).2.2,(settled f).trans (and_iff_right use)⟩

end Obligations.Audit.BookRemedyRegister
