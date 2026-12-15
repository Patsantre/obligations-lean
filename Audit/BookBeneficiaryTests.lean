import Audit.BookBeneficiaryCapital
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

def check (xs : List Point) :=
  xs.all fun a => xs.all fun b =>
    decide (a.attributable ≤ b.attributable + (a.reimbursed-b.reimbursed))

theorem check_iff (xs : List Point) : check xs = true ↔ compatible xs := by
  simp [check,compatible,fits,List.all_eq_true]

theorem unique (paid loss : Nat) (xs : List Point) (n b : Nat) (time : n ≤ paid) :
    ((∃ f, consistent paid loss xs f) ∧ (∀ f, consistent paid loss xs f → f n = b)) ↔
      compatible (anchors paid loss xs) ∧ lower (anchors paid loss xs) n = b ∧
        upper (anchors paid loss xs) n loss = b := by
  constructor
  · rintro ⟨⟨f,h⟩,one⟩
    have comp := ((possible paid loss xs n _ time).mp ⟨f,h,rfl⟩).1
    have bound := nonempty paid loss xs n time comp
    obtain ⟨u,hu,low⟩ := (possible paid loss xs n _ time).mpr ⟨comp,Nat.le_refl _,bound⟩
    obtain ⟨v,hv,high⟩ := (possible paid loss xs n _ time).mpr ⟨comp,bound,Nat.le_refl _⟩
    exact ⟨comp,low.symm.trans (one u hu),high.symm.trans (one v hv)⟩
  rintro ⟨c,l,u⟩
  obtain ⟨f,h,_⟩ := (possible paid loss xs n b time).mpr ⟨c,by omega,by omega⟩
  refine ⟨⟨f,h⟩,fun a ha => ?_⟩
  obtain ⟨_,x,y⟩ := (possible paid loss xs n _ time).mp ⟨a,ha,rfl⟩
  omega

def contradictory := anchors 130 60 [⟨40,30⟩,⟨50,45⟩]
def records := anchors 130 60 [⟨40,30⟩,⟨60,40⟩]

theorem conflict :
    allocate (pockets 130 40) 60 (some (assigned 60 30)) = .ok (assigned 60 30) ∧
    allocate (pockets 130 50) 60 (some (assigned 60 45)) = .ok (assigned 60 45) ∧
    check contradictory = false := by exact ⟨rfl,rfl,rfl⟩

theorem limits :
    check records = true ∧ lower records 50 = 30 ∧ upper records 50 60 = 40 ∧
    lower records 40 = 30 ∧ upper records 40 60 = 30 := by decide

end Obligations.Audit.BookBeneficiary
