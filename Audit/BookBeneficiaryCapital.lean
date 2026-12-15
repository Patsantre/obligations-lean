import Audit.BookBeneficiaryInterval
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

def pockets (paid n : Nat) : Shares := ⟨paid-n,n,0⟩
def assigned (loss b : Nat) : Shares := ⟨loss-b,b,0⟩

theorem admissible (paid loss : Nat) (xs : List Point) (f : Nat → Nat)
    (h : allowed f) (rows : extendsRows f (anchors paid loss xs)) (n : Nat) (time : n ≤ paid) :
    allocate (pockets paid n) loss (some (assigned loss (f n))) = .ok (assigned loss (f n)) := by
  have a : f 0 = 0 := rows ⟨0,0⟩ (by simp [anchors])
  have b : f paid = loss := rows ⟨paid,loss⟩ (by simp [anchors])
  have := h n 0
  have := h n paid
  have := h paid n
  rw [GuaranteeLossConsistency.allocation_proved]
  simp [GuaranteeLossConsistency.feasible,Shares.total,pockets,assigned]
  omega

def consistent (paid loss : Nat) (xs : List Point) (f : Nat → Nat) :=
  allowed f ∧ extendsRows f (anchors paid loss xs) ∧
  ∀ n ≤ paid, allocate (pockets paid n) loss (some (assigned loss (f n))) =
    .ok (assigned loss (f n))

theorem possible (paid loss : Nat) (xs : List Point) (n b : Nat) (time : n ≤ paid) :
    (∃ f, consistent paid loss xs f ∧ f n = b) ↔
      compatible (anchors paid loss xs) ∧ lower (anchors paid loss xs) n ≤ b ∧
        b ≤ upper (anchors paid loss xs) n loss := by
  rw [← interval paid loss xs n b time]
  constructor
  · rintro ⟨f,⟨a,u,_⟩,e⟩
    exact ⟨f,a,u,e⟩
  rintro ⟨f,h,u,e⟩
  exact ⟨f,⟨h,u,admissible paid loss xs f h u⟩,e⟩

theorem nonempty (paid loss : Nat) (xs : List Point) (n : Nat) (time : n ≤ paid)
    (h : compatible (anchors paid loss xs)) :
    lower (anchors paid loss xs) n ≤ upper (anchors paid loss xs) n loss :=
  ((interval paid loss xs n _ time).mp
    ⟨_,lower_allowed _,interpolates _ h,rfl⟩).2.2

end Obligations.Audit.BookBeneficiary
