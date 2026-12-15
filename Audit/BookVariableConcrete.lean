import Audit.BookVariableUniversal
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
local notation "Q" => ctx policy
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
open BookSuretyPayment BookCoercion
local notation "P" => snd2.suspension.get (by rfl)
variable (mode : BookCoercion.Reading) (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
variable (loss : Nat) (bound : loss ≤ 450) (rows : List Point) (delta : Int)
def concrete := BookGround.verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P loss none bound (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F

  ∧ sameHistory (L over) award2 loss none bound (by intro _ h; contradiction) rows delta

theorem concrete_iff :
    concrete mode part objected intact yes seq loss bound rows delta ↔
      ∃ i, amounts ⟨450,loss,420,0,none⟩ rows = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have main := combined105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P loss none bound (by intro _ h; contradiction)
    delta rows invoice true 50 continued j groupCase (job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (valid mode) invoice_link path_ok attempt_ok
  have permission := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  exact main.trans (and_iff_right permission)

theorem no_observations :
    concrete mode part objected intact yes seq loss bound [] delta ↔
      ((loss-420 : Nat) : Int) ≤ delta ∧ delta ≤ (min loss 30 : Nat) := by
  rw [concrete_iff]
  simp [amounts,range,scan,start,intervalAt]
  constructor
  · rintro ⟨_,⟨_,⟨_,rfl⟩,rfl⟩,l,u⟩
    simp only at l u
    omega
  · intro h
    exact ⟨_,⟨_,⟨by omega,rfl⟩,rfl⟩,by simp only; omega,by simp only; omega⟩

theorem each_loss :
    ∃ delta, concrete .author part objected intact yes seq loss bound [] delta := by
  refine ⟨↑(min loss 30),?_⟩
  rw [no_observations]
  omega
end Obligations.Audit.BookVariable
