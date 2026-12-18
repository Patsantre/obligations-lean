import Audit.Trial272.Kernel
import Audit.BookReceiptRisk
import Audit.BookReceiptWait

namespace Obligations.Audit.Trial272.Receipt
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookReceipt PaymentAllocation ProperRecipient
def pair : Sales Nat Nat Nat :=
  ⟨20,10,⟨7,71,100,4,.unsecured⟩,⟨8,81,60,7,.unsecured⟩,by decide⟩

namespace P024
/- 2.6/1 · 49:12 · Obligations.Audit.BookReceipt.actual_receipt
Покупатель 10, продавец 20, представитель 30. Проверяется платёж по договору 7 на 100. Договор 8 на 60 остаётся отдельным · Стоимость вручения наличных в счёт первого договора
Сарбаш и две версии о бывшем полномочии в проекте. При расхождении представлены обе ведомости.
Передано 100 в день 4. Если получатель посредник, продавцу поступают 30 в день 6 и 70 в день 8. Статус 0 без полномочия, 1 действующее, 2 прежнее без предъявления при добросовестном незнании. При получении самим продавцом дальнейшие записи не прибавляются.
Поля фактов · who:получатель;power:полномочие;cut:срез
Поля ведомости · creditAmt:учтено;due:остаток 7;unrelated:остаток 8;full:полностью
Для получателя без полномочий важна дата фактического поступления. При полномочии достаточно вручения. Спор о прежнем полномочии перестаёт влиять после поступления всей суммы.
Разрыв по непредъявленной прежней доверенности оставлен открытым. Фактическая передача до дня 4 отсутствует. -/
def docketKey : String := "Покупатель 10, продавец 20, представитель 30. Проверяется платёж по договору 7 на 100. Договор 8 на 60 остаётся отдельным · Стоимость вручения наличных в счёт первого договора"

def inputs : List Input :=
  [hearing docketKey [30,0] 8 20 0,
   hearing docketKey [30,0] 7 20 0,
   hearing docketKey [30,0] 5 20 0,
   hearing docketKey [30,1] 5 20 0,
   hearing docketKey [20,0] 5 20 0,
   hearing docketKey [30,2] 5 20 0,
   hearing docketKey [30,2] 7 20 0,
   hearing docketKey [30,2] 8 20 0,
   hearing docketKey [30,1] 3 20 0,
   hearing docketKey [30,1] 4 20 0]

def cashRoute (a : Authority) : BookReceipt.Route :=
  ⟨⟨4,100⟩,a,[⟨6,30⟩,⟨8,70⟩],by decide,by simp⟩

def actual (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let power := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let auth : Authority := if power == 0 then .unauthorized else if power == 1 then .authorized else .formerPower false .neitherKnewNorShouldHaveKnown
  let r := cashRoute auth
  let t : RecipientPayment.Tender pair := ⟨.first,who,⟨.assertionOnly,some 4,true,.statutory,none,none,none⟩⟩
  let display := fun n => [n,pair.first.priceRubles-n,pair.second.priceRubles,bit (n == 100)]
  match report r cut t with
  | some n => one (display n)
  | none => [display (credit r cut t),display (credit (broad r) cut t)]

def separate (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let power := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let x := if cut < 6 then 0 else if cut < 8 then 30 else 100
  let early := [x,100-x,60,bit (cut≥8)]
  let allPaid := [100,0,60,1]
  if cut < 4 then one [0,100,60,0] else if who == 20 || power == 1 || cut ≥ 8 then one allPaid
  else if power == 2 then [early,allPaid] else one early

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [creditAmt,due,unrelated,full] =>
    creditAmt+due==100 && unrelated==60 && full==bit (due==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,0,60,1]],[[30,70,60,0]],[[0,100,60,0]],[[100,0,60,1]],[[100,0,60,1]],[[0,100,60,0],[100,0,60,1]],[[30,70,60,0],[100,0,60,1]],[[100,0,60,1]],[[0,100,60,0]],[[100,0,60,1]]] := by
  rw [trial.replay checked]
  rfl
end P024

namespace P025
/- 2.6/2 · 51:6 · Obligations.Audit.BookReceipt.special
Покупатель 10, продавец 20, представитель 30. Проверяется платёж по договору 7 на 100. Договор 8 на 60 остаётся отдельным · Требование нотариального подтверждения до передачи
Сарбаш, отдельно проверяются специальное требование и основание ожидания.
Личность подтверждена в день 4, в этот же день запрошено доказательство. 1 бумага от представителя, 0 от кредитора. Подтверждение кредитора или нотариуса в день 6 при наличии. По договорному каналу подтверждения ещё нет.
Поля фактов · agent:от представителя;custom:договорный порядок;direct:ответ 20;paper:нотариальное;ready:готовность;cut:день
Поля ведомости · request:нотариальный запрос;missing:ожидается документ;excuse:ожидание оправдано
Договорный канал сохраняет основание ожидания, исключая специальный запрос. Без готовности ожидание само по себе не оправдывает задержку.
Проверка документов не устанавливает фактическое полномочие. Дальнейшее зачисление — вопрос 2.6/1. -/
def docketKey : String := "Покупатель 10, продавец 20, представитель 30. Проверяется платёж по договору 7 на 100. Договор 8 на 60 остаётся отдельным · Требование нотариального подтверждения до передачи"

def inputs : List Input :=
  [hearing docketKey [1,0,1,0,1] 5 20 0,
   hearing docketKey [1,0,1,0,1] 6 20 0,
   hearing docketKey [1,0,0,0,1] 6 20 0,
   hearing docketKey [1,0,0,1,1] 6 20 0,
   hearing docketKey [0,0,1,0,1] 5 20 0,
   hearing docketKey [1,1,1,0,1] 5 20 0,
   hearing docketKey [1,0,1,0,0] 5 20 0,
   hearing docketKey [1,1,1,0,1] 6 20 0]

def actual (ev : Input) : Outcomes :=
  let agent := ev.history.2.getD 0 0
  let custom := ev.history.2.getD 1 0
  let direct := ev.history.2.getD 2 0
  let paper := ev.history.2.getD 3 0
  let ready := ev.history.2.getD 4 0
  let cut := ev.cut.day
  let p : Presentation := ⟨if on agent then .simplePaperFromAgent else .paperDirectFromCreditor, some 4,true,if on custom then .agreedChannel else .statutory,if on direct then some 6 else none,if on paper then some 6 else none,none⟩
  one [bit (p.mayAskForNotarialProofUnder312_2 cut),bit (p.proofOutstanding cut),bit (p.waitExcused cut (some 4) (on ready))]

def separate (ev : Input) : Outcomes :=
  let agent := ev.history.2.getD 0 0
  let custom := ev.history.2.getD 1 0
  let direct := ev.history.2.getD 2 0
  let paper := ev.history.2.getD 3 0
  let ready := ev.history.2.getD 4 0
  let cut := ev.cut.day
  let needed := agent * bit (on custom || cut < 6 || direct+paper == 0)
  one [(1-custom)*needed,needed,ready*needed]

def balance (ev : Input) (sheet : Record) : Bool :=
  let custom := ev.history.2.getD 1 0
  let ready := ev.history.2.getD 4 0
  match sheet with
  | [request,missing,excuse] =>
    request ≤ missing && excuse == ready * missing && request*custom == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1]],[[0,0,0]],[[1,1,1]],[[0,0,0]],[[0,0,0]],[[0,1,1]],[[1,1,0]],[[0,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P025

end Obligations.Audit.Trial272.Receipt
