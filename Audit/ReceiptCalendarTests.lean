import Audit.ReceiptCalendar
import Audit.TurnoverCalendarTests

namespace Obligations.Audit.ReceiptCalendarTests
open ClaimTransfer ReceiptCalendar TurnoverCalendarTests CalendarGridTests

def sample : NoticeCalendar.Case Nat Nat String Unit :=
  let row : Entry Nat (Posting Nat String Unit) := ⟨1,40,⟨11,3⟩,
    .payAllocated ⟨"покупатель","продавец",(),4,false⟩ 0⟩
  {paid with series.base.payments := [row]}

def remitted : NoticeCalendar.Case Nat Nat String Unit :=
  let row : Entry Nat (Posting Nat String Unit) := ⟨1,41,⟨11,5⟩,
    .forward 40 ⟨"продавец","плательщик",(),1,false⟩⟩
  {sample with series.base.payments := sample.series.base.payments ++ [row]}

def a : Demand := ⟨⟨11,4⟩,1⟩
def b : Demand := ⟨⟨14,0⟩,2⟩
def c : Demand := ⟨⟨14,0⟩,1⟩

def verifyAll (label : String) (actual expected : Option Bool) : IO Unit := do
  unless actual = expected do throw (IO.userError label)

#eval show IO Unit from do
  let run := verified sample [] [early,late]
  verifyAll "первый срез" (run [a]) (some true)
  verifyAll "второй срез" (run [b]) (some true)
  verifyAll "общая сумма" (run [a,c]) (some true)
  verifyAll "две квалификации" (run [a,b]) (some false)
  verifyAll "порядок" (run [b,a]) (some false)
  verifyAll "документ" (verified sample [report 2] [early,late] [a,c]) (some false)
  verifyAll "передача одной единицы"
    (verified remitted [] [early,late] [{a with amount := 2},c]) (some true)
  verifyAll "пропуск передачи"
    (verified remitted [] [early,late] [{a with amount := 2},b]) (some false)
  verifyAll "нет сверки" (verified ({sample with copies := []} : NoticeCalendar.Case Nat Nat String Unit) [] [early,late] [a,c]) none

end Obligations.Audit.ReceiptCalendarTests
