import Audit.Trial272.Kernel
import Audit.BookReleaseFirst
import Audit.BookReleaseService
import Audit.BookReleaseTests

namespace Obligations.Audit.Trial272.Ending
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Termination

namespace P147
/- 3.23/1 · 193:24 · Obligations.Audit.BookRelease.possible
Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Последний платёж по прежнему вызову и конец срока
Сарбаш о двух основаниях прекращения. Возможное первое событие — реконструкция при неполном времени. Платёж по раннему вызову после срока отдельно допускается моделью.
Платёж по надлежащему ранее заявленному вызову относится к той же гарантии. День известен, метка 9 означает отсутствие порядка внутри дня. Для доступа проверяются только новые вызовы.
Поля фактов · qty:уплачено;whenPaid:день платежа;slot:момент;cut:день оценки
Поля ведомости · paidFirst:могла быть первой выплата;expiredFirst:мог быть первым срок;certainPaid:выплата всегда среди первых;certainExpiry:срок всегда среди первых;newClaim:открыт новый вызов
В один день неизвестный момент платежа допускает совпадение со сроком. Срок в момент 0 не может быть позже первого события. При 399 одного платежа недостаточно.
Причины совпадают по времени только при допустимом равенстве моментов. Дальнейшая судьба уже предъявленного требования вынесена в отдельную трактовку. -/
def docketKey : String := "Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Последний платёж по прежнему вызову и конец срока"

def inputs : List Input :=
  [hearing docketKey [400,21,9] 22 22 0,
   hearing docketKey [400,21,1] 22 22 0,
   hearing docketKey [400,21,0] 22 22 0,
   hearing docketKey [400,20,9] 22 22 0,
   hearing docketKey [400,22,9] 22 22 0,
   hearing docketKey [399,21,9] 22 22 0,
   hearing docketKey [399,21,9] 20 22 0,
   hearing docketKey [400,20,9] 20 22 0]

def actual (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let whenPaid := ev.history.2.getD 1 0
  let slot := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let p : Fact := ⟨.statutory .paid,⟨whenPaid,if slot==9 then none else some slot⟩⟩
  let e := BookRelease.ended
  let events := (if qty≥400 && whenPaid≤cut then [p] else []) ++ (expiry 20 ⟨cut,9⟩).toList
  let alternatives := firstEvents events
  one [bit (alternatives.contains p),bit (alternatives.contains e),bit (BookRelease.fixed events p),bit (BookRelease.fixed events e),bit (accessAt events false false true == .accepting)]

def separate (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let whenPaid := ev.history.2.getD 1 0
  let slot := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let got := qty==400 && whenPaid≤cut
  let due := cut>20
  let early := got && whenPaid<21
  let joint := got && whenPaid==21
  one [bit (early || (joint && (slot==0 || slot==9))),bit (due && !early),bit (early || (joint && slot==0)),bit (due && !early),bit (!due && !got)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [paidFirst,expiredFirst,certainPaid,certainExpiry,newClaim] =>
    certainPaid≤paidFirst && certainExpiry≤expiredFirst && newClaim==bit (paidFirst+expiredFirst==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0,1,0]],[[0,1,0,1,0]],[[1,1,1,1,0]],[[1,0,1,0,0]],[[0,1,0,1,0]],[[0,1,0,1,0]],[[0,0,0,0,1]],[[1,0,1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P147

namespace P148
/- 3.23/2 · 194:40 · Obligations.Audit.BookRelease.return_test
Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Возврат экземпляра при отказе фонда от прав
Сарбаш о возврате документа по условию гарантии. Эквивалент принят отдельным соглашением.
Банк обусловил прекращение возвратом. Заявление в день 14, предмет возвращён в 15. Событие 0 нет, 1 отказ, 2 соглашение. Предмет 0 нет, 1 копия, 2 подлинник, 3 принятый эквивалент.
Поля фактов · actN:событие;item:возвращено;cut:день
Поля ведомости · live:новые вызовы;back:возвращён документ;pending:не завершено;why:1 отказ 2 соглашение 3 срок
Без подлинника заявление остаётся незавершённым. Возврат подлинника завершает отказ, а при соглашении достаточен также принятый эквивалент. Срок истекает самостоятельно.
Действие условия проверено для этой формы гарантии. Утрата подлинника и замена без согласия не рассмотрены. -/
def docketKey : String := "Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Возврат экземпляра при отказе фонда от прав"

def inputs : List Input :=
  [hearing docketKey [1,2] 16 21 0,
   hearing docketKey [1,1] 16 21 0,
   hearing docketKey [1,0] 16 21 0,
   hearing docketKey [1,2] 14 21 0,
   hearing docketKey [2,2] 16 21 0,
   hearing docketKey [2,3] 16 21 0,
   hearing docketKey [0,0] 16 21 0,
   hearing docketKey [0,0] 21 21 0]

def actual (ev : Input) : Outcomes :=
  let actN := ev.history.2.getD 0 0
  let item := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let events := match actN with | 0 => [] | 1 => [BookRelease.offer] | _ => [BookRelease.agreement]
  let k : Release.ReturnedItem := match item with | 1 => .copyOnly | 2 => .issuedInstrument | _ => .acceptedEquivalent
  let xs := events ++ (if item>0 then [BookRelease.back k] else [])
  match BookRelease.state false xs cut with
  | .ok (a,why,ret,wait) =>
    let r := match why with
      | [.statutory .waiver] => 1
      | [.statutory .agreement] => 2
      | [.statutory .expired] => 3
      | [] => 0
      | _ => 9
    one [bit (a == .accepting),bit ret,wait,r]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let actN := ev.history.2.getD 0 0
  let item := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let got := bit (cut≥15 && item≥2)
  let closed := if cut>20 then 3 else got*actN
  one [bit (closed==0),got,bit (actN>0 && got==0),closed]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [live,back,pending,why] =>
    live==bit (why==0) && pending+back≤1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,0,1]],[[1,0,1,0]],[[1,0,1,0]],[[1,0,1,0]],[[0,1,0,2]],[[0,1,0,2]],[[1,0,0,0]],[[0,0,0,3]]] := by
  rw [trial.replay checked]
  rfl
end P148

namespace P149
/- 3.23/3 · 195:25 · Obligations.Audit.BookRelease.knowledge_test
Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Узнал ли банк о прекращении и известил ли принципала
Сарбаш, уведомление принципала после знания. Отправка содержательного извещения как самостоятельное доказательство знания — реконструкция.
Срок истёк к началу дня 21. Отдельная запись знания в момент 1 может отсутствовать. Если письмо есть, отправлено в 1, к 2 ожидается получение. Срез в 3.
Поля фактов · evidence:запись знания;sent:есть письмо;principal:адресат принципал;content:сообщено прекращение;tick:доставка
Поля ведомости · known:знание установлено;received:получено;late:просрочка
Доставка после предельного момента поздняя даже при полном содержании. Осмысленное отправленное письмо само подтверждает знание. Пустое письмо такого эффекта не даёт.
Неустановленное знание не означает своевременности. Последний допустимый момент взят из фабулы. -/
def docketKey : String := "Документ «г», банк и фонд, принципал «наследник». Лимит 400. Последний день действия 20, у первого мгновения следующего дня номер 0 · Узнал ли банк о прекращении и известил ли принципала"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1,2] 21 21 0,
   hearing docketKey [1,1,0,1,2] 21 21 0,
   hearing docketKey [1,1,1,0,2] 21 21 0,
   hearing docketKey [1,1,1,1,3] 21 21 0,
   hearing docketKey [0,1,1,1,2] 21 21 0,
   hearing docketKey [0,0,1,1,2] 21 21 0,
   hearing docketKey [1,0,1,1,2] 21 21 0,
   hearing docketKey [0,1,1,0,2] 21 21 0]

def actual (ev : Input) : Outcomes :=
  let evidence := ev.history.2.getD 0 0
  let sent := ev.history.2.getD 1 0
  let principal := ev.history.2.getD 2 0
  let content := ev.history.2.getD 3 0
  let tick := ev.history.2.getD 4 0
  let m := BookRelease.message (if on principal then "наследник" else "фонд") (on content)
  let msgs := if on sent then [{m with delivered := some ⟨21,tick⟩}] else []
  match BookRelease.response (if on evidence then [BookRelease.knowledge] else []) msgs with
  | .ok .knowledgeUnproved => one [0,0,0]
  | .ok (.due ⟨"банк","наследник",.perform (.termination "г")⟩ ⟨21,1⟩ dst how) => one [1,bit dst.isSome,bit (how == .late)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let evidence := ev.history.2.getD 0 0
  let sent := ev.history.2.getD 1 0
  let principal := ev.history.2.getD 2 0
  let content := ev.history.2.getD 3 0
  let tick := ev.history.2.getD 4 0
  let knew := max evidence (sent*content)
  let got := sent*principal*content
  one [knew,got,knew-got*bit (tick≤2)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let principal := ev.history.2.getD 2 0
  match sheet with
  | [known,received,late] =>
    received≤known && late≤known && received≤principal
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0]],[[1,0,1]],[[1,0,1]],[[1,1,1]],[[1,1,0]],[[0,0,0]],[[1,0,1]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P149

end Obligations.Audit.Trial272.Ending
