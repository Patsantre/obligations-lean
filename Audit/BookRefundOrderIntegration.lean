import Audit.BookRefundOrderCases
namespace Obligations.Audit.BookRefundOrder
open BookRefund BookUndue BookPostings BookChronology BookFill
open PersonalLiquidationConsistency (Sequence)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
  (delta : Int) (xs : Lawsuits String String)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable (x e : Nat) (v : Option Nat) (p : Proof) (rs : List Row)
    (os : Sources) (n m : Nat) (d : Case) (ss : List Step)
local notation "c₀" => heirCase x e v p rs n
local notation "at₀" => stamp 13
def integrated :=
  linked mode part objected intact yes seq delta xs x e v p rs os n m [d] (wiresOf ss) ∧
  ascending ss = true ∧ (∀ s ∈ ss, applicableTo at₀ c₀ d s) ∧
  holds (pairAt at₀ c₀ d) ss (initial c₀ d)

theorem exact105 :
    integrated mode part objected intact yes seq delta xs x e v p rs os n m d ss ↔
    (0 ≤ delta ∧ delta ≤ 30) ∧ sufficient e v ∧ m = 0 ∧
      verifyPair at₀ at₀ os ss c₀ d = true := by
  rw [integrated,BookRefund.joint105,all_steps,exact_pair,audit_exact]
  simp only [agreed,and_assoc]

theorem result105 (h : integrated mode part objected intact yes seq delta xs x e v p rs os n m d ss) :
    m = 0 ∧ compute ss ⟨p.portion,d.p.portion⟩ = .ok ⟨n,d.remaining⟩ := by
  obtain ⟨_,_,z,ok⟩ := (exact105 ..).mp h
  exact ⟨z,balances _ _ _ _ _ _ ((exact_pair ..).mp ok)⟩

theorem witness105 (b : 0 ≤ delta ∧ delta ≤ 30) :
    integrated mode part objected intact yes seq delta xs 110 15 (some 115) (proof 6)
      [refund 2,subsequent "часть" 2] (catalog 6 6) 2 0 (twoRows "второй" 0 3) [step 2 3,nextStep] := by
  rw [exact105]
  exact ⟨b,by simp [sufficient],rfl,history.2.1⟩

theorem distinction (b : 0 ≤ delta ∧ delta ≤ 30) :
    linked mode part objected intact yes seq delta xs 110 15 (some 115) (proof 6)
      [refund 1] (catalog 6 6) 5 0 [second 3] [bank 4 0] ∧
    ¬ integrated mode part objected intact yes seq delta xs 110 15 (some 115) (proof 6)
      [refund 1] (catalog 6 6) 5 0 (second 3) [step 4 0] := by
  rw [BookRefund.joint105,exact105]
  exact ⟨⟨b,by simp [sufficient],rfl,two_splits.1⟩,fun h => Bool.noConfusion
    (tie_cases.1.symm.trans h.2.2.2)⟩

end Obligations.Audit.BookRefundOrder
