import Audit.BookVariableProjection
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


def data : Data :=
  ⟨l.contract.paid,loss,BookBank.reimburse l,v.grossLiability,proved.map (·.principal)⟩

local notation "D" => data l v loss proved

theorem allocation (xs : List Point) (b : Nat) (ok : allowedAt D xs b)
    (delta : Int) (eq : ((loss-b : Nat) : Int) - v.grossLiability = delta)
    (separate : BookBank.separate l v) :
    BookBankGap.fits B (some delta) (assigned loss b) (v.grossLiability,v.grossLiability) := by
  have bound : b ≤ loss := loss_bound _ _ _ ok
  obtain ⟨_,u,fixed,f,⟨_,_,alloc⟩,atN⟩ := ok
  have h := alloc (D).received u
  rw [atN,GuaranteeLossConsistency.allocation_proved] at h
  refine ⟨⟨h,?_⟩,(BookBank.charge_read l v separate).1,?_⟩
  · intro s hs
    change proved = some s at hs
    have e : b = s.principal := fixed s.principal (by simp [data,hs])
    have total := (proof s hs).1
    have zero : s.surety ≤ 0 := (proof s hs).2.2.2
    cases s
    simp [Shares.total,assigned] at *
    omega
  · intro z hz
    cases hz
    exact eq

theorem accepted (xs : List Point) (delta : Int)
    (h : ∃ i, amounts D xs = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2)
    (separate : BookBank.separate l v) : BookBankGap.passes B delta = true := by
  obtain ⟨b,good,eq⟩ := (exact_amounts ..).mp h
  apply (BookBankGap.test_exact B delta BookReadings.sarbash).mpr
  apply (BookBankGap.works_exact ..).mpr
  exact ⟨_,_,allocation l v loss proved limitLoss proof xs b good delta eq separate⟩
end Obligations.Audit.BookVariable
