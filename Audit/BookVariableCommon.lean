import Audit.BookVariableLedger
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.GuarantorLiability (Award)
variable {P : Type} [DecidableEq P] (l : BookBank.Ledger P) (v : Award String P)
    (loss : Nat) (proved : Option Shares)
    (limitLoss : loss ≤ l.contract.paid)
    (proof : ∀ s, proved = some s → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss s)
local notation "B" => BookBankGap.fromLedger l v loss proved limitLoss proof
local notation "D" => data l v loss proved

def sameHistory (xs : List Point) (delta : Int) :=
  (∃ p, scan start xs = some p ∧ p.reimbursed ≤ BookBank.reimburse l) ∧
  ∃ f, consistent l.contract.paid loss xs f ∧
    BookBankGap.fits B (some delta) (assigned loss (f (BookBank.reimburse l)))
      (v.grossLiability,v.grossLiability)

theorem history_iff (xs : List Point) (delta : Int) (separate : BookBank.separate l v) :
    sameHistory l v loss proved limitLoss proof xs delta ↔
    ∃ i, amounts D xs = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2 := by
  rw [exact_amounts]
  constructor
  · rintro ⟨clock,f,good,⟨_,est⟩,_,difference⟩
    have money := (BookBank.covered l).2.1
    have n : (D).received ≤ (D).paid := Nat.le.intro money
    refine ⟨f (BookBank.reimburse l),⟨clock,n,?_,f,good,rfl⟩,difference delta rfl⟩
    intro b hb
    change proved.map (·.principal) = some b at hb
    cases h : proved with
    | none => simp [h] at hb
    | some s =>
      have same := est s h
      simp [h] at hb
      exact (congrArg Shares.principal same).symm.trans hb
  · rintro ⟨b,h,e⟩
    obtain ⟨f,good,eq⟩ := h.2.2.2
    have bank := allocation l v loss proved limitLoss proof xs b h delta e separate
    rw [← eq] at bank
    exact ⟨h.1,f,good,bank⟩
end Obligations.Audit.BookVariable
