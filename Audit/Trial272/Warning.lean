import Audit.Trial272.Kernel
import Audit.BookWarningDuty
import Audit.BookWarningReport
import Audit.BookWarningTests

namespace Obligations.Audit.Trial272.Warning
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety

namespace P111
/- 3.11/1 · 156:9 · Obligations.Audit.BookWarning.difference
По отдельности проверяются спор Д и П о цене после принятого платежа и две последовательные выплаты по одному просроченному долгу · Поставка К, возражение Д на 600 после выплаты П
Сарбаш различает сообщение и передачу доказательств. Совпадение двух упущений у автора открыто. Основное буквальное и прежнее программное прочтения сопоставлены раздельно.
Извещение должника в день 2, возражение известно с 2, доказательство с 4, последняя возможность 5. Платёж П 2100 в день 6. Отдельного судебного акта нет.
Поля фактов · reportDay:день сообщения;proofDay:день доказательств;omitted:П промолчал;hold:есть соглашение
Поля ведомости · mainSum:буквально Д→П;altSum:по прежнему Д→П;split:расхождение;proofDue:не передано
При одном своевременном сообщении, непередаче доказательства и молчании П расхождение 600. Устранение любого из этих условий закрывает расхождение.
Суммы сравниваются по двум трактовкам. Одновременное взыскание исключено. Автор не решает эту комбинацию прямо. -/
def docketKey : String := "По отдельности проверяются спор Д и П о цене после принятого платежа и две последовательные выплаты по одному просроченному долгу · Поставка К, возражение Д на 600 после выплаты П"

def inputs : List Input :=
  [hearing docketKey [3,6,1,0] 6 6 0,
   hearing docketKey [3,5,1,0] 6 6 0,
   hearing docketKey [6,6,1,0] 6 6 0,
   hearing docketKey [3,6,0,0] 6 6 0,
   hearing docketKey [3,6,1,1] 6 6 0,
   hearing docketKey [3,4,1,0] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let reportDay := ev.history.2.getD 0 0
  let proofDay := ev.history.2.getD 1 0
  let omitted := ev.history.2.getD 2 0
  let hold := ev.history.2.getD 3 0
  let n := {BookWarning.exampleNotice with reportedToSurety := .received reportDay, evidenceSent := .received proofDay, response := if on omitted then .omitted else .raised, retainedByAgreement := on hold}
  let ds := [DisclosedDefence.mk (.suspendedPrice 600) n]
  let main := BookWarning.primaryClaim BookWarning.paidLater BookWarning.disputed 5 6 ds
  let alt := transferredClaim BookWarning.paidLater BookWarning.disputed 5 6 ds
  match main,alt with
  | .ok (some ⟨"Д","П",.perform x⟩),.ok (some ⟨"Д","П",.perform y⟩) =>
    one [x,y,bit (BookWarning.primary n != n.status),bit (BookWarning.missing n).provideEvidence]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let reportDay := ev.history.2.getD 0 0
  let proofDay := ev.history.2.getD 1 0
  let omitted := ev.history.2.getD 2 0
  let hold := ev.history.2.getD 3 0
  let canUse := hold==1 || (reportDay≤5 && proofDay≤5)
  let fork := !canUse && omitted==1 && reportDay≤5
  one [if canUse then 1500 else 2100,if canUse || fork then 1500 else 2100,bit fork,bit (proofDay>5)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [mainSum,altSum,split,proofDue] =>
    mainSum==altSum+600*split && split≤proofDue
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2100,1500,1,1]],[[1500,1500,0,0]],[[2100,2100,0,1]],[[2100,2100,0,1]],[[1500,1500,0,1]],[[1500,1500,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P111

namespace P112
/- 3.11/2 · 157:27 · Obligations.Audit.BookWarning.posted_twice
По отдельности проверяются спор Д и П о цене после принятого платежа и две последовательные выплаты по одному просроченному долгу · Два платежа по требованию на 290 и возврат К→П
Сарбаш. После двух платежей выбрано одно средство устранения повторного получения, без совмещения с регрессом.
Д платит в день 2, П в день 3. Д знает о поручителе. Если сообщение доставлено, П получил его до второго платежа. Остаток и повторение рассчитываются из кассы.
Поля фактов · first:Д уплатил;second:П уплатил;warned:извещение П
Поля ведомости · booked:зачислено от П;excess:избыток;twice:повторение;refund:специальный возврат;pending:обычная реституция;debt:остаток
При двух платежах 290 второй полностью повторен. Из 310 только 290 связаны с первой уплатой. Извещение переводит вопрос в отдельный порядок.
Отдельно не решается судьба незачисленного излишка сверх повторения. Общий возврат при осведомлённости требует дальнейшей проверки. -/
def docketKey : String := "По отдельности проверяются спор Д и П о цене после принятого платежа и две последовательные выплаты по одному просроченному долгу · Два платежа по требованию на 290 и возврат К→П"

def inputs : List Input :=
  [hearing docketKey [290,290,0] 3 3 0,
   hearing docketKey [0,290,0] 3 3 0,
   hearing docketKey [290,290,1] 3 3 0,
   hearing docketKey [80,290,0] 3 3 0,
   hearing docketKey [80,200,0] 3 3 0,
   hearing docketKey [290,310,0] 3 3 0,
   hearing docketKey [290,0,0] 3 3 0]

def actual (ev : Input) : Outcomes :=
  let first := ev.history.2.getD 0 0
  let second := ev.history.2.getD 1 0
  let warned := ev.history.2.getD 2 0
  let p := {BookWarning.twice BookAccessory.base with debtorPayment := ⟨2,first⟩, suretyPayment := ⟨3,second⟩, debtorFirst := by change 2 ≤ (3 : Nat); decide}
  let notice : PaymentNotice := if on warned then ⟨true,.received 3,true,false⟩ else BookWarning.absent
  match p.post with
  | .error _ => []
  | .ok z =>
    let claim := p.elect notice 3 .refundFromCreditor
    let tailPart := match claim with
      | .ok a => (a.repeated,0)
      | .error (.assessOrdinaryRestitution _) => (0,1)
      | _ => (0,0)
    one [z.creditedFromSurety,z.excess,z.repeated,tailPart.1,tailPart.2,290-first-z.creditedFromSurety]

def separate (ev : Input) : Outcomes :=
  let first := ev.history.2.getD 0 0
  let second := ev.history.2.getD 1 0
  let warned := ev.history.2.getD 2 0
  let x := first+second-290
  let y := min first x
  one [second-x,x,y,y*(1-warned),warned*bit (0<y),290-(first+second)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let first := ev.history.2.getD 0 0
  let second := ev.history.2.getD 1 0
  match sheet with
  | [booked,excess,twice,refund,_,debt] =>
    first+booked+debt==290 && booked+excess==second && refund≤twice && twice≤excess
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,290,290,290,0,0]],[[290,0,0,0,0,0]],[[0,290,290,0,1,0]],[[210,80,80,80,0,0]],[[200,0,0,0,0,10]],[[0,310,290,290,0,0]],[[0,0,0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P112

end Obligations.Audit.Trial272.Warning
