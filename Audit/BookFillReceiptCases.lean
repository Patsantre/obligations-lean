import Audit.BookFillReceiptProgram
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology PerformanceActors Consistency
open BookPaymentLiabilityTests (c)
open BookSuretyPayment (last)
local notation "Q" => ctx policy
def later : Filing String String := {suit with atTime := ⟨6,0⟩}
def endDate : Moment := ⟨7,0⟩
def both : Balances := ⟨1000,1000⟩
def partialSale : Distribution := ⟨300,0,0,⟨700,1000⟩⟩
def majorSale : Distribution := ⟨700,0,0,⟨300,1000⟩⟩
def excessSale : Distribution := ⟨1000,1000,200,⟨0,0⟩⟩
variable (cash amount : Nat) (d : Distribution) (xs : Lawsuits String String)
def scenario := Realized limited Q ⟨none,.prohibited⟩ cappedOut endDate 8 amount both cash 5 d
def answer (n : Nat) :=
  afterReceipt limited Q ⟨none,.prohibited⟩ xs 1500 100 c 1500 cappedOut endDate 8 amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d Tests.tail n

theorem minor : scenario 300 500 partialSale :=
  ⟨by rfl,by decide,by decide,by decide,by rfl,by rfl,by rfl,by rfl⟩

theorem major : scenario 700 300 majorSale :=
  ⟨by rfl,by decide,by decide,by decide,by rfl,by rfl,by rfl,by rfl⟩

theorem complete_sale : scenario 1200 0 splitSale :=
  ⟨by rfl,by decide,by decide,by decide,by rfl,by rfl,by rfl,by rfl⟩

theorem surplus_sale : scenario 2200 0 excessSale :=
  ⟨by rfl,by decide,by decide,by decide,by rfl,by rfl,by rfl,by rfl⟩

theorem answer_exact (good : scenario cash amount d) (n : Nat) :
    let t := summaryOf (receive cappedOut 5 d) endDate 8 xs
    answer cash amount d xs n ↔ lo amount t ≤ n ∧ n ≤ hi amount t := by
  obtain ⟨run,before,after,_,link,pr,_⟩ := limited_run
  have allowed := (BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl _).mpr rfl
  exact receipt_exact limited Q ⟨none,.prohibited⟩ xs 1500 100 c 1500 cappedOut endDate 8 amount (some 16) 40
    staff (evidence true) none ordinary both cash 5 d Tests.tail checked run before after
    (by decide) (by rw [pr]; decide) link (fault_valid true) staff_link (by rfl) good allowed n

end Obligations.Audit.BookFill.ChargeTests
