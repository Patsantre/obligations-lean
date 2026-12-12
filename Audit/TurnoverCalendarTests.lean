import Audit.TurnoverRange
import Audit.CalendarGridTests

namespace Obligations.Audit.TurnoverCalendarTests
open ClaimTransfer Bargain NoticeCalendarTests CalendarGridTests NoticeDiagnosis TurnoverCalendar

def early : Observation String := ⟨⟨11,2⟩,.payee "плательщик"⟩
def late : Observation String := ⟨⟨14,0⟩,.payee "фонд"⟩

def entry (debt lo hi : Nat) : Test paid :=
  ⟨⟨14,0⟩,fun s o => some (s.account.remaining == debt && s.account.holder == "фонд" &&
    s.account.discharged == 12000 - debt && o == ⟨lo,hi,0⟩)⟩

def due (cash : Nat) : Test paid := TurnoverRange.determined paid ⟨14,0⟩ cash

def report (n : Nat) : Attribution Nat String :=
  ⟨33,1,40,"продавец","плательщик",n,⟨14,0⟩⟩

def laterReceipt : NoticeCalendar.Case Nat Nat String Unit :=
  let row : Entry Nat (Posting Nat String Unit) := ⟨1,41,⟨12,3⟩,
    .payAllocated ⟨"покупатель","продавец",(),1000,false⟩ 0⟩
  {paid with series.base.payments := paid.series.base.payments ++ [row]}

def split : Test laterReceipt :=
  ⟨⟨14,0⟩,fun s o => some (s.account.remaining == 7000 &&
    s.collected "продавец" "плательщик" == 4000 &&
    s.collected "продавец" "фонд" == 1000 && o == ⟨4000,4000,0⟩)⟩

#eval show IO Unit from do
  verify "до письма" (search paid [] [left,right,late] [entry 8000 4000 4000]) .compatible
  verify "после письма" (search paid [] [early,late] [entry 12000 0 4000]) .compatible
  verify "несовместимость" (search paid [] [early,late] [entry 8000 4000 4000]) .incompatible
  verify "недостаточно сведений" (search paid [] [early,late] [due 1500]) .unresolved
  verify "возможная сумма" (search paid [] [early,late] [TurnoverRange.feasible paid ⟨14,0⟩ 1500]) .compatible
  verify "вне границ" (search paid [] [early,late] [due 4001]) .incompatible
  verify "нижняя граница" (search paid [] [early,late] [due 0]) .unresolved
  verify "верхняя граница" (search paid [] [early,late] [due 4000]) .unresolved
  verify "квалификация" (search paid [report 1500] [early,late] [due 1500]) .compatible
  verify "другая сумма" (search paid [report 1500] [early,late] [due 4000]) .incompatible
  verify "расхождение" (search paid [report 1500,report 4000] [early,late] [due 4000]) .unresolved
  verify "два получателя" (search laterReceipt [] [left,late] [split]) .compatible

end Obligations.Audit.TurnoverCalendarTests
