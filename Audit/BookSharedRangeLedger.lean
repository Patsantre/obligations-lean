import Audit.BookSharedRangeBound
namespace Obligations.Audit.BookSharedRange
open BookBeneficiary BookVariable
open BookSharedHistory (pool)
set_option maxHeartbeats 1500000

open IndependentGuarantee.GuarantorLiability (Award)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P : Type} [DecidableEq P] (l : BookBank.Ledger P) (v : Award String P)
    (loss : Nat) (proved : Option Shares)
    (limitLoss : loss ≤ l.contract.paid)
    (proof : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss s)
local notation "B" => BookBankGap.fromLedger l v loss proved limitLoss proof
local notation "D" => data l v loss proved

def sameCurve (ls : List (List Point)) (delta : Int) :=
  (∀ xs ∈ ls, ordered D xs) ∧
  ∃ f, consistent l.contract.paid loss (pool ls) f ∧
    BookBankGap.fits B (some delta) (assigned loss (f (BookBank.reimburse l)))
      (v.grossLiability,v.grossLiability)

theorem fits (ls : List (List Point)) (delta : Int) (separate : BookBank.separate l v) :
    sameCurve l v loss proved limitLoss proof ls delta ↔
      ∃ i, summary D ls = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2 := by
  rw [signed]
  constructor
  · rintro ⟨clock,f,good,⟨_,est⟩,_,difference⟩
    have n : (D).received ≤ (D).paid := Nat.le.intro (BookBank.covered l).2.1
    refine ⟨f (BookBank.reimburse l),⟨clock,n,?_,f,good,rfl⟩,difference delta rfl⟩
    intro b hb
    change proved.map (·.principal) = some b at hb
    cases h : proved with
    | none => simp [h] at hb
    | some s =>
      have same := est s h
      simp [h] at hb
      exact (congrArg Shares.principal same).symm.trans hb
  rintro ⟨b,⟨clock,n,fixed,f,good,eq⟩,e⟩
  have empty : allowedAt D [] b := by
    refine ⟨⟨start,rfl,Nat.zero_le _⟩,n,fixed,f,⟨good.1,?_,good.2.2⟩,eq⟩
    intro x h
    apply good.2.1
    simp [anchors] at h ⊢
    exact h.imp_right Or.inl
  have bank := allocation l v loss proved limitLoss proof [] b empty delta e separate
  rw [← eq] at bank
  exact ⟨clock,f,good,bank⟩

theorem passes (ls : List (List Point)) (delta : Int)
    (h : sameCurve l v loss proved limitLoss proof ls delta) :
    BookBankGap.passes B delta = true := by
  apply (BookBankGap.test_exact B delta BookReadings.sarbash).mpr
  apply (BookBankGap.works_exact ..).mpr
  obtain ⟨_,f,_,fit⟩ := h
  exact ⟨_,_,fit⟩

end Obligations.Audit.BookSharedRange
