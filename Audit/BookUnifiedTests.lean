import Audit.BookUnifiedDecision
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def solutions (xs : List Point) :=
  ((BookBridge.through 30).map Int.ofNat).filter (accept xs)

variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)

theorem all_answers (xs : List Point) (d : Int) :
    d ∈ solutions xs ↔ joint mode part objected intact yes seq xs d := by
  rw [← decision]
  simp only [solutions,List.mem_filter,List.mem_map,BookBridge.mem]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have limits : 0 ≤ d ∧ d ≤ 30 := by
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1
  have hd : (d.toNat : Int) = d := Int.toNat_of_nonneg limits.1
  exact ⟨d.toNat,by omega,hd⟩

theorem impossible (xs : List Point) :
    solutions xs = [] ↔ ¬ ∃ d, joint mode part objected intact yes seq xs d := by
  simp only [← all_answers mode part objected intact yes seq]
  cases solutions xs with
  | nil => simp
  | cons x ys => exact iff_of_false (by simp) (fun h => h ⟨x,by simp⟩)

def firstRecord : Point := ⟨410,25⟩
def secondRecord : Point := ⟨410,30⟩

theorem both_separate :
    joint mode part objected intact yes seq [firstRecord] 20 ∧
    joint mode part objected intact yes seq [secondRecord] 20 := by
  rw [← decision,← decision]
  decide

theorem together :
    ¬ ∃ d, joint mode part objected intact yes seq [firstRecord,secondRecord] d := by
  rw [← impossible]
  decide

theorem narrowed : solutions [firstRecord] = [25,24,23,22,21,20,19,18,17,16,15] := by decide

theorem all_primary :
    ∀ d : Int, 0 ≤ d → d ≤ 30 → joint .author part objected intact yes seq [] d := by
  intro d l h
  rw [← decision]
  have hb : ((50-d).toNat : Int) = 50-d := Int.toNat_of_nonneg (by omega)
  change (decide (0 ≤ d ∧ d ≤ 30) && true && decide (20 ≤ (50-d).toNat ∧ (50-d).toNat ≤ 50)) = true
  simp
  omega
end Obligations.Audit.BookUnified
