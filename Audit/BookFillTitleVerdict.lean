import Audit.BookFillTitleJoint
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
open ClaimTransfer Formality

def noAllocation :=
  let f := titleFile limited splitSale provedIV endDate caseIV
  {f with payments := [⟨"поставка",caseIV.receipt,caseIV.received,.pay ⟨"Д","П",(),100,false⟩⟩]}

theorem allocation_required :
    noAllocation.atTime caseIV.received = .error .paymentAllocation ∧
    (titleFile limited splitSale provedIV endDate caseIV).atTime caseIV.received = .ok paidIV :=
  ⟨by rfl,by rfl⟩

abbrev Report32 := (k : TitleKey) → TitleValue String String k
def complete32 (g : DealFacts String String) (report : Report32) (n : Nat) :=
  joint32 limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV g paidIV Tests.tail report n

theorem complete32_exact (g : DealFacts String String)
    (valid : TitleOK limited splitSale provedIV endDate g paidIV)
    (matched : sameDocument limited splitSale provedIV endDate g)
    (report : Report32) (n : Nat) :
    complete32 g report n ↔ n = 0 ∧ report = observed g := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold complete32
  rw [joint32_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale provedIV g paidIV Tests.tail report
    checked run before after (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link
    (by rfl) complete_sale (by unfold balancedBefore; decide) proved_ok valid allowed,
    and_iff_right matched]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega

theorem registry_difference :
    complete32 caseIV (observed caseIV) 0 ∧ complete32 enteredIV (observed enteredIV) 0 ∧
    (∀ n, ¬ complete32 caseIV (observed enteredIV) n) ∧
    (∀ n, ¬ complete32 enteredIV (observed caseIV) n) := by
  have ne : observed caseIV ≠ observed enteredIV := by
    intro e
    have same := congrFun e .form
    rw [transfer_tests.2.2.1,transfer_tests.2.2.2.1] at same
    cases same
  exact ⟨(complete32_exact _ basicIV matching.1 _ _).mpr ⟨rfl,rfl⟩,
    (complete32_exact _ registeredIV matching.2 _ _).mpr ⟨rfl,rfl⟩,
    fun n h => ne ((complete32_exact _ basicIV matching.1 _ n).mp h).2.symm,
    fun n h => ne ((complete32_exact _ registeredIV matching.2 _ n).mp h).2⟩

end Obligations.Audit.BookFill.ChargeTests
