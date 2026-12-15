import Audit.BookFillSuccessorProgram
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy

def dealIV : Resale String String :=
  ⟨"выплата","квитанция","уступка","Ц",⟨5,1⟩,600,⟨6,1⟩,true,false,⟨6,0⟩,[⟨5,2⟩]⟩

def provedIV := {dealIV with possible := []}
def missingIV := {dealIV with proved := false,elapsed := true,quantity := 900,arisen := ⟨6,2⟩}

theorem deal_ok : ResaleOK limited splitSale dealIV 5 endDate :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by intro t h; simp [dealIV] at h; subst t; decide⟩

theorem proved_ok : ResaleOK limited splitSale provedIV 5 endDate :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by intro t h; cases h⟩

theorem missing_ok : ResaleOK limited splitSale missingIV 5 endDate :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,deal_ok.dates⟩

def combinedIV (m : Resale String String) (n : Nat) (report : LedgerIV String String) :=
  jointIV limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale m Tests.tail n report

theorem combined_exact (m : Resale String String) (ok : ResaleOK limited splitSale m 5 endDate)
    (n : Nat) (report : LedgerIV String String) :
    combinedIV m n report ↔ n = 0 ∧ report = ledgerIV limited 1500 splitSale m endDate := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  unfold combinedIV
  rw [jointIV_exact limited Q ⟨none,.prohibited⟩ [later] 1500 100 c 1500 cappedOut endDate 8 0 (some 16) 40
    staff (evidence true) none ordinary both 1200 5 splitSale m Tests.tail checked run before after
    (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link (by rfl) complete_sale
    (by unfold balancedBefore; decide) ok allowed]
  apply and_congr_left
  intro _
  change (0 ≤ n ∧ n ≤ 0) ↔ n = 0
  omega

theorem outcomes :
    (∃ o, combinedIV dealIV 0 o ∧ o .payment = .ok (1000,1000) ∧
      o .assignment = ⟨"Ц",600,200,0,0⟩ ∧ o .defence = .error .delivery) ∧
    (∃ o, combinedIV provedIV 0 o ∧ o .advice = ⟨"Ц",some "уступка",[],none⟩ ∧ o .defence = .ok true) ∧
    (∃ o, combinedIV missingIV 0 o ∧ o .assignment = ⟨"Ц",800,0,0,0⟩ ∧
      o .advice = ⟨"Ц",some "уступка",["уступка"],some "П"⟩ ∧ o .defence = .ok false) :=
  ⟨⟨_,(combined_exact _ deal_ok _ _).mpr ⟨rfl,rfl⟩,by rfl,by rfl,by rfl⟩,
   ⟨_,(combined_exact _ proved_ok _ _).mpr ⟨rfl,rfl⟩,by rfl,by rfl⟩,
   ⟨_,(combined_exact _ missing_ok _ _).mpr ⟨rfl,rfl⟩,by rfl,by rfl,by rfl⟩⟩

theorem no_double_count (n : Nat) (o : LedgerIV String String) (h : combinedIV missingIV n o) :
    (o .assignment).holderLeft ≠ 900 ∧ (o .assignment).holderLeft + (o .assignment).retainedLeft +
      splitSale.toSurety = 1000 := by
  rw [((combined_exact _ missing_ok n o).mp h).2]
  exact ⟨by decide,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
