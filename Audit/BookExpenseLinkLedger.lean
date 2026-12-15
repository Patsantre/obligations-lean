import Audit.BookExpenseLinkAssessment
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def split (d : Int) := assigned 50 (burden d)
def fields (d : Int) := BookBankGap.sheet (split d) (BookBankGap.result actual false)

theorem ledger (d : Int) (o : BookBankGap.Field → Int) :
    BookBankGap.possible actual (some d) BookReadings.sarbash o ↔
    (0 ≤ d ∧ d ≤ 30) ∧ o = fields d := by
  have witness (h : 0 ≤ d ∧ d ≤ 30) :
      BookBankGap.possible actual (some d) BookReadings.sarbash (fields d) :=
    (BookBankGap.range_exact ..).mpr ⟨_,_,BookUnified.shares105 d h.1 h.2,rfl⟩
  constructor
  · intro yes
    obtain ⟨a,b,h,_⟩ := (BookBankGap.range_exact ..).mp yes
    have hd := (BookBankGap.actual_range d).mp
      ((BookBankGap.works_exact ..).mpr ⟨a,b,h⟩)
    exact ⟨hd,BookBankGap.ledger_unique (L over) award2 50 none check2.2.2.2.2.2.2.2
      d BookReadings.sarbash (show 50 ≤ 450 by decide) (by intro _ bad; contradiction)
      o _ yes (witness hd)⟩
  rintro ⟨hd,rfl⟩
  exact witness hd

theorem allocated (d : Int) (h : 0 ≤ d ∧ d ≤ 30) :
    allocate ⟨30,420,0⟩ 50 (some (split d)) = .ok (split d) :=
  (GuaranteeLossConsistency.allocation_proved ..).mpr
    (BookUnified.shares105 d h.1 h.2).1.1

theorem amounts (d : Int) (h : 0 ≤ d ∧ d ≤ 30) :
    (split d).bank = d.toNat ∧ (split d).principal = burden d ∧
    (split d).surety = 0 ∧ (split d).bank + (split d).principal = 50 := by
  change 50 - (50 - d).toNat = d.toNat ∧ _ ∧ _ ∧
    50 - (50 - d).toNat + (50 - d).toNat = 50
  have hd : (d.toNat : Int) = d := Int.toNat_of_nonneg h.1
  have hb : ((50-d).toNat : Int) = 50-d := Int.toNat_of_nonneg (by omega)
  exact ⟨by omega,rfl,rfl,by omega⟩

end Obligations.Audit.BookExpenseLink
