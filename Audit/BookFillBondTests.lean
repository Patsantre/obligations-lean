import Audit.BookFillBondGap
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy

def ordinary : Hearing String String := {secured := "поставка"}
def pleaded := {ordinary with underlyingLimitation := .expiryPleadedBySurety}
def splitSale : Distribution := ⟨1000,200,0,⟨0,800⟩⟩

variable (h : Hearing String String) (pool : Balances) (n : Nat) (x : Option Nat)
  (y : Option Distribution)

def recovery :=
  ∃ z, twentyOne limited Q ⟨none,.prohibited⟩ [suit] 1500 100 c 1500 cappedOut cut 7 500 x 40
    staff (evidence true) none h pool 1200 Tests.tail n y z

theorem recovery_exact :
    recovery h pool n x y ↔ heard limited h = .ok 1500 ∧ pool = ⟨1000,1000⟩ ∧
      y = some splitSale ∧ n = 500 ∧ x = some 16 := by
  obtain ⟨run,before,after,_⟩ := limited_run
  unfold recovery
  rw [bond_projection limited Q ⟨none,.prohibited⟩ [suit] 1500 100 c 1500 cappedOut cut 7 500 x 40
    staff (evidence true) none h pool 1200 Tests.tail checked (by decide)
    (last limited cappedOut 1500 1500 run before after) (fault_valid true),
    and_iff_right staff_link,cap_exact]
  have bal : bookBalance limited cappedOut = .ok ⟨1000,1000⟩ := by rfl
  rw [bal,Except.ok.injEq,eq_comm (a := (⟨1000,1000⟩ : Balances))]
  apply and_congr_right
  intro _
  apply and_congr_right
  rintro rfl
  rfl

theorem cap_sale :
    recovery ordinary ⟨1000,1000⟩ n x y ↔ y = some splitSale ∧ n = 500 ∧ x = some 16 := by
  rw [recovery_exact,and_iff_right (by rfl : heard limited ordinary = .ok 1500),and_iff_right rfl]

theorem stale :
    ¬recovery ordinary ⟨500,1000⟩ n x y ∧ ¬recovery pleaded pool n x y := by
  rw [recovery_exact,recovery_exact]
  refine ⟨fun h => (by decide : (⟨500,1000⟩ : Balances) ≠ ⟨1000,1000⟩) h.2.1,fun h => ?_⟩
  have bad := h.1
  rw [show heard limited pleaded = .ok 0 by rfl] at bad
  exact (by decide : 0 ≠ 1500) (Except.ok.inj bad)

theorem separate_priority :
    payout ⟨some 400,.prohibited⟩ ⟨1000,1000⟩ 1200 sarbash = some splitSale ∧
    payout ⟨some 400,.prohibited⟩ ⟨1000,1000⟩ 1200 {sarbash with agreedPriority := true} =
      some ⟨800,400,0,⟨200,600⟩⟩ ∧
    payout ⟨some 1001,.prohibited⟩ ⟨1000,1000⟩ 1200 {sarbash with agreedPriority := true} = none :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookFill.ChargeTests
