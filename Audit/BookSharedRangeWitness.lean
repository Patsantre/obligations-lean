import Audit.BookSharedRangePlan
import Obligations.Consistency
namespace Obligations.Audit.BookSharedRange
open BookVariable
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
variable (loss : Nat) (bound : loss ≤ 450) (rows : List (List Point)) (delta : Int)
def casePlan := BookGround.verified105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" award2 snd2.review P loss none bound (by intro _ h; contradiction)
    (some delta) invoice true 50 continued j groupCase (job mode) returned counter F

  ∧ sameCurve (L over) award2 loss none bound (by intro _ h; contradiction) rows delta

theorem casePlan_iff :
    casePlan mode part objected intact yes seq loss bound rows delta ↔
      ∃ i, summary ⟨450,loss,420,0,none⟩ rows = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2 := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have main := shared105 limited Q ⟨none,.prohibited⟩ 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV enteredIV paidIV
    (L over) "кандидат" rates award2 snd2.review P loss none bound (by intro _ h; contradiction)
    delta rows invoice true 50 continued j groupCase (job mode) returned counter F
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale staff_valid (by unfold balancedBefore; decide) proved_ok registeredIV
    (finish_ok part objected intact yes seq) check2 rfl rfl counter_link (valid mode) invoice_link path_ok attempt_ok
  have permission := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  exact main.trans (and_iff_right permission)

def journals (b : Nat) : List (List Point) := [[⟨0,0⟩],[⟨420,b⟩]]

theorem witness105 (b : Nat) (partBound : b ≤ 420) (total : b ≤ loss) (bank : loss-b ≤ 30) :
    casePlan mode part objected intact yes seq loss bound (journals b) ((loss-b : Nat) : Int) := by
  rw [casePlan_iff,signed]
  refine ⟨b,⟨?_,by simp,by simp,?_⟩,by simp⟩
  · intro xs h
    simp [journals] at h
    rcases h with rfl|rfl
    · exact ⟨start,by decide,Nat.zero_le _⟩
    refine ⟨⟨420,b⟩,?_,by simp⟩
    simp [BookVariable.scan,BookVariable.step,start,partBound]
  · have first : BookVariable.scan start (BookSharedHistory.pool (journals b)) = some ⟨420,b⟩ := by
      change BookVariable.scan start [⟨0,0⟩,⟨420,b⟩] = _
      simp [BookVariable.scan,BookVariable.step,start,partBound]
    apply (interpolate _ _ _ _ _ _ first (by simp) (by simp)).mpr
    simp [BookVariable.step,total,bank]

theorem unique105 (b : Nat)
    (ok : casePlan mode part objected intact yes seq loss bound (journals b) delta) :
    delta = ((loss-b : Nat) : Int) := by
  rw [casePlan_iff,signed] at ok
  obtain ⟨z,⟨_,_,_,f,⟨_,rows,_⟩,atCut⟩,eq⟩ := ok
  have observed : f 420 = b := rows ⟨420,b⟩ (by simp [anchors,BookSharedHistory.pool,journals,List.bind])
  change f 420 = z at atCut
  rw [← eq,← atCut,observed]
  simp

theorem populated :
    ∃ b, ∃ d, casePlan mode part objected intact yes seq loss bound (journals b) d := by
  exact ⟨min loss 420,_,witness105 mode part objected intact yes seq loss bound (min loss 420)
    (by omega) (by omega) (by omega)⟩

end Obligations.Audit.BookSharedRange
