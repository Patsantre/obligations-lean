import Audit.FundedCalendar
import Audit.ReceiptCalendarTests

namespace Obligations.Audit.FundedCalendarTests
open ClaimTransfer FundedSeries FundedCalendar ReceiptCalendarTests TurnoverCalendarTests
open ThirdPartyBookTests ThirdPartyPayment

def h := (assessment (some 9) False).history
def r : Register Nat Nat String :=
  {through := remitted.through,copies := remitted.copies,
   payments := remitted.series.base.payments,later := remitted.series.subsequent}

theorem source : book h r = remitted := by rfl

def gift := {h with toFile := file 11 .agreedGift}
def own := {h with toFile := file 11 .dischargesOwnDebt}
def otherBasis := {h with payment.internalBasis := .noStatutoryClaim}

def sameTime : Register Nat Nat String :=
  {r with payments := [⟨1,40,⟨11,0⟩,.payAllocated ⟨"покупатель","продавец",(),4,false⟩ 0⟩]}

def paidAtOpening := ReceiptCalendar.Demand.mk ⟨11,0⟩ 4

#eval show IO Unit from do
  let before := {a with amount := 2}
  let cuts := [early,late]
  verifyAll "переход и передача" (test h r [] cuts [before,c]) (some true)
  verifyAll "повторное взыскание" (test h r [] cuts [before,b]) (some false)
  verifyAll "сведения о платеже" (test h r [report 1] cuts [before,c]) (some false)
  verifyAll "дарение" (test gift r [] cuts [before,c]) none
  verifyAll "собственный долг" (test own r [] cuts [before,c]) none
  verifyAll "несогласованное основание" (test otherBasis r [] cuts [before,c]) none
  verifyAll "до поступления" (test h {r with through := ⟨10,0⟩} [] [] []) none
  verifyAll "срез до перехода" (test h r [] [] [⟨⟨10,0⟩,0⟩]) none
  verifyAll "момент перехода" (test h sameTime [] [] [paidAtOpening]) (some true)

end Obligations.Audit.FundedCalendarTests
