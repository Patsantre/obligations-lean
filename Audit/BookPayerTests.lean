import Audit.BookPayerDefects
import Audit.BookPayerTable
namespace Obligations.Audit.BookPayer
open Consistency Composition

open ThirdPartyPayment PaymentComponents BookReceipt SubstitutePerformance

def garden (late : Bool) : Offer313 := ⟨.money late,.absent,.absent,false,true⟩

theorem garden_cases :
    author (garden false) true = true ∧ (garden false).mustAccept = false ∧
    author (garden true) true = true ∧ (garden true).mustAccept = true ∧
    (garden false).creditorInDefault true = false := by decide

theorem levy_and_default :
    let rent : Offer313 := ⟨.money true,.absent,.absent,false,true⟩
    let tenant : Offer313 := ⟨.money false,.absent,.existsButNotKnowable,false,true⟩
    rent.mustAccept = true ∧ tenant.mustAccept = true ∧
    rent.creditorInDefault true = true ∧ tenant.creditorInDefault true = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem gift_and_debt :
    let d := Debt.mk 10 5 35 4
    (shares d 25 statutory .agreedGift).performer = 0 ∧
    (shares d 25 statutory .dischargesOwnDebt).performer = 0 ∧
    (shares d 25 statutory .independentUncompensatedInterest).performer = 10 ∧
    (covered d 25 statutory).recover 28 = ⟨28,0,0⟩ ∧
    (shares d 25 statutory .independentUncompensatedInterest).recover 28 = ⟨25,3,0⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem principal_gap :
    let d := Debt.mk 10 40 100 0
    let amt := fun r k => (shares d (credit r k (person false)) statutory
      .independentUncompensatedInterest).performer
    amt disputed 3 = 0 ∧ amt (broad disputed) 3 = 100 ∧
    amt disputed 4 = 100 ∧ amt (broad disputed) 4 = 100 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookPayer
