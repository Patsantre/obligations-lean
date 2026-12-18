import Audit.Trial272.Kernel
import Audit.BookPauseAuthority
import Audit.BookPauseCases
import Audit.BookPauseCutsNotice
import Audit.BookPauseGrounds
import Audit.BookPauseRoute
import Audit.BookSecurityGapsCore

namespace Obligations.Audit.Trial272.Suspension
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
def evidence (n : Nat) := if n==2 then none else some (on n)
def routeCode (a : GuaranteeResponse.Route Nat Nat) := match a with
  | .ordinary .noBalance => 0
  | .ordinary _ => 1
  | .suspended .. => 2
  | .refuse .. => 3
  | .unresolvedHold .. => 4
  | .payAfterHold _ => 5
  | _ => 9

namespace P140
/- 3.21/1 · 188:31 · Obligations.Audit.BookPause.refusal
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Отказ банка при пропуске срока или ненадлежащем акте
Сарбаш, самостоятельное основание отказа имеет приоритет перед обсуждением паузы.
Основное письмо в момент 4, приложение в 5. Конечный день 30. Приостановление заявлено в 33.2. Остаток по надлежащему требованию отдельно читается из отчёта проверки.
Поля фактов · closing:закрытие;actDoc:акт 8;hold:пауза
Поля ведомости · route:1 обычный 2 пауза 3 отказ;expiry:просрочено;missing:не тот акт;due:остаток
При запоздалом или лишённом акта пакете отказ сохраняется даже в период паузы. При надлежащем пакете остаётся требование на 17.
Пауза по подозрению и установленное основание отказа различаются. Разобрана одна причина за раз. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Отказ банка при пропуске срока или ненадлежащем акте"

def inputs : List Input :=
  [hearing docketKey [4,1,1] 33 33 0,
   hearing docketKey [5,1,1] 33 33 0,
   hearing docketKey [5,0,1] 33 33 0,
   hearing docketKey [5,1,0] 33 33 0,
   hearing docketKey [4,1,0] 33 33 0,
   hearing docketKey [5,0,0] 33 33 0]

def actual (ev : Input) : Outcomes :=
  let closing := ev.history.2.getD 0 0
  let actDoc := ev.history.2.getD 1 0
  let hold := ev.history.2.getD 2 0
  let f := BookReviewCuts.file (some true) (on actDoc) .linked .dispatch (some closing) none
  let p := if on hold then BookPauseCuts.hold else {BookPauseCuts.hold with hold := none}
  match handle f p BookReviewCuts.now with
  | .ok (some z) =>
    let why := z.review.refusalReasons
    let amount := match z.review.outstanding with
      | some ⟨2,3,.perform ⟨.money 7,n⟩⟩ => n
      | none => 0
      | _ => 99
    one [routeCode z.action,bit (why.contains .expired),bit (why.contains (.nonconforming (.missing 8))),amount]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let closing := ev.history.2.getD 0 0
  let actDoc := ev.history.2.getD 1 0
  let hold := ev.history.2.getD 2 0
  if closing<5 then one [3,1,0,0] else if actDoc==0 then one [3,0,1,0] else one [1+hold,0,0,17]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [route,expiry,missing,due] =>
    (route==3)==(expiry+missing>0) && due==17*(1-expiry-missing)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,1,0,0]],[[2,0,0,17]],[[3,0,1,0]],[[1,0,0,17]],[[3,1,0,0]],[[3,0,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P140

namespace P141
/- 3.21/2 · 189:31 · Obligations.Audit.BookPause.justified
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Действительно ли банк мог приостановить исполнение
Сарбаш о разумном сомнении. Последствия дефекта продолжительности при отсутствии оценки оставлены открытыми.
Приостановление начато в 33.2. Выявлено сомнение в достоверности первого приложения. Достоверность основания 1 да, 0 нет, 2 сведений недостаточно. День выявления может оказаться позднее решения.
Поля фактов · supportN:разумное основание;found:выявлено;daysN:срок;cut:срез
Поля ведомости · authority:1 оправдано 0 нет 2 открыто;route:1 обычно 2 пауза 4 неопределённо 5 выплатить;stayed:сумма законной паузы
Основание до начала позволяет удержать 17 до предела. Позднее узнавание не оправдывает паузу. Избыточная продолжительность без оценки эффекта не даёт определённой санкции.
Это один из видов сомнений из книги. Неисполнение по существу и ложность документов тут не устанавливаются. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Действительно ли банк мог приостановить исполнение"

def inputs : List Input :=
  [hearing docketKey [1,32,7] 34 41 0,
   hearing docketKey [0,32,7] 34 41 0,
   hearing docketKey [2,32,7] 34 41 0,
   hearing docketKey [1,34,7] 34 41 0,
   hearing docketKey [1,32,8] 34 41 0,
   hearing docketKey [1,32,7] 40 41 0,
   hearing docketKey [1,32,7] 41 41 0]

def actual (ev : Input) : Outcomes :=
  let supportN := ev.history.2.getD 0 0
  let found := ev.history.2.getD 1 0
  let daysN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let h := BookPauseCuts.pause BookReviewCuts.now (evidence supportN) daysN
  let z := {h with grounds := [⟨.unreliableAnnex 1 0,some ⟨found,1⟩,evidence supportN⟩]}
  let p := {BookPauseCuts.hold with hold := some z}
  match handle BookReviewCuts.normal p ⟨cut,2⟩ with
  | .ok (some r) =>
    match r.suspension with
    | some s =>
      let a := match s.authority ⟨cut,2⟩ with | .justified => 1 | .undetermined => 2 | _ => 0
      let n := match r.action with | .suspended ⟨2,3,.perform ⟨.money 7,u⟩⟩ _ => u | _ => 0
      one [a,routeCode r.action,n]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let supportN := ev.history.2.getD 0 0
  let found := ev.history.2.getD 1 0
  let daysN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if cut≥41 then one [0,5,0] else if supportN==0 || found>33 then one [0,1,0] else
  if daysN>7 || supportN==2 then one [2,4,0] else one [1,2,17]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [authority,route,stayed] =>
    stayed==authority%2*17 && (route !=2 || authority==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,17]],[[0,1,0]],[[2,4,0]],[[0,1,0]],[[2,4,0]],[[1,2,17]],[[0,5,0]]] := by
  rw [trial.replay checked]
  rfl
end P141

namespace P142
/- 3.21/3 · 190:31 · Obligations.Audit.BookPause.notice_deadline
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Адресат и дата сообщения об отказе либо паузе
Сарбаш, срок отказа и незамедлительное сообщение о паузе обоим участникам. Установленное окно проверки относится к отказу.
Письмо об отказе по просроченному комплекту. Для отдельной ветви приостановления в 33.2 переданы основания и срок либо только основания. Другая сторона получает полный комплект непосредственно.
Поля фактов · toParty:адресат отказа;delivered:доставлено;termSent:срок паузы назван бенефициару;served:доставлено принципалу
Поля ведомости · refusal:1 вовремя 2 поздно;received:сообщён отказ получателю 3;beneficiary:сообщена пауза 3;principal:сообщена пауза 1
Отказ доставленный 3 в последний день своевременен. После этого дня сообщение запоздало. Для паузы полнота сообщения проверяется по каждому адресату.
Это альтернативные ветви журнала подачи. Пауза по надлежащему комплекту не совмещается с отказом из-за просрочки другого комплекта. Срок незамедлительности не заменён пятью днями. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Адресат и дата сообщения об отказе либо паузе"

def inputs : List Input :=
  [hearing docketKey [3,37,1,1] 42 42 0,
   hearing docketKey [3,38,1,1] 42 42 0,
   hearing docketKey [0,37,1,1] 42 42 0,
   hearing docketKey [3,37,0,1] 42 42 0,
   hearing docketKey [3,37,1,0] 42 42 0,
   hearing docketKey [3,36,1,1] 42 42 0]

def actual (ev : Input) : Outcomes :=
  let toParty := ev.history.2.getD 0 0
  let delivered := ev.history.2.getD 1 0
  let termSent := ev.history.2.getD 2 0
  let served := ev.history.2.getD 3 0
  let p := BookPauseCuts.answer toParty delivered
  let msg : Nat → Bool → Message Nat Nat := fun (who : Nat) (complete : Bool) => Message.mk 100 17 2 who BookReviewCuts.now BookReviewCuts.now (.suspension [.unreliableAnnex 1 0] (if complete then some (.days 7) else none))
  let acts := [msg 3 (on termSent)] ++ (if on served then [msg 1 true] else [])
  let holdP := {BookPauseCuts.hold with messages := acts}
  match notices BookReviewCuts.late p BookPauseCuts.later,holdNotices BookReviewCuts.normal holdP BookPauseCuts.later with
  | .ok [s],.ok [a,b] =>
    let x := match s.timeliness BookPauseCuts.later with | .timely => 1 | .late => 2 | _ => 9
    one [x,bit s.completeAt.isSome,bit (a.timeliness BookPauseCuts.later == .timely),bit (b.timeliness BookPauseCuts.later == .timely)]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let toParty := ev.history.2.getD 0 0
  let delivered := ev.history.2.getD 1 0
  let termSent := ev.history.2.getD 2 0
  let served := ev.history.2.getD 3 0
  one [if toParty==3 && delivered≤37 then 1 else 2,bit (toParty==3),termSent,served]

def balance (ev : Input) (sheet : Record) : Bool :=
  let termSent := ev.history.2.getD 2 0
  let served := ev.history.2.getD 3 0
  match sheet with
  | [refusal,received,beneficiary,principal] =>
    (refusal==2 || received==1) && beneficiary==termSent && principal==served
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1,1]],[[2,1,1,1]],[[2,0,1,1]],[[1,1,0,1]],[[1,1,1,0]],[[1,1,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P142

namespace P143
/- 3.21/4 · 191:10 · Obligations.Audit.BookPause.damages_test
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Причинные расходы из-за приостановления
Сарбаш. Убытки возможны и у бенефициара, и у принципала, при причинной связи с необоснованной паузой.
Расход 91 понесён в день 34, установлен в 35. Причина и обоснованность паузы имеют три значения 1 да, 0 нет, 2 неизвестно. Третье лицо 0 вне обеих ролей.
Поля фактов · grounds:обоснована;who:понёс расход;cause:связь;lossN:размер
Поля ведомости · status:1 возместить 0 нет 2 связь открыта 3 пауза спорна;recipient:получатель;amount:возместить
При необоснованной паузе и доказанной связи банк возмещает сумму фактическому потерпевшему 1 или 3. Для постороннего и при отсутствии связи этого требования нет.
Открытые связь и правомерность имеют разные статусы. Сложение пересекающихся потерь нескольких лиц здесь не производится. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Причинные расходы из-за приостановления"

def inputs : List Input :=
  [hearing docketKey [0,3,1,20] 42 42 0,
   hearing docketKey [1,3,1,20] 42 42 0,
   hearing docketKey [0,1,1,20] 42 42 0,
   hearing docketKey [0,0,1,20] 42 42 0,
   hearing docketKey [0,3,0,20] 42 42 0,
   hearing docketKey [0,3,2,20] 42 42 0,
   hearing docketKey [2,3,1,20] 42 42 0,
   hearing docketKey [0,3,1,7] 42 42 0]

def actual (ev : Input) : Outcomes :=
  let grounds := ev.history.2.getD 0 0
  let who := ev.history.2.getD 1 0
  let cause := ev.history.2.getD 2 0
  let lossN := ev.history.2.getD 3 0
  let p := BookPauseCuts.proceeding BookReviewCuts.now (evidence grounds) 7
  match BookPauseCuts.cost p who (evidence cause) lossN with
  | .ok [⟨2,x,.perform ⟨.money 7,n⟩⟩] => one [1,x,n]
  | .ok [] => one [0,0,0]
  | .error .causalLink => one [2,0,0]
  | .error .holdUnresolved => one [3,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let grounds := ev.history.2.getD 0 0
  let who := ev.history.2.getD 1 0
  let cause := ev.history.2.getD 2 0
  let lossN := ev.history.2.getD 3 0
  if grounds==2 then one [3,0,0] else if grounds==1 || who==0 || cause==0 then one [0,0,0]
  else if cause==2 then one [2,0,0] else one [1,who,lossN]

def balance (ev : Input) (sheet : Record) : Bool :=
  let who := ev.history.2.getD 1 0
  let cause := ev.history.2.getD 2 0
  let lossN := ev.history.2.getD 3 0
  match sheet with
  | [status,recipient,amount] =>
    amount==lossN*bit (status==1) && recipient==who*bit (status==1) && (amount==0 || cause==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,3,20]],[[0,0,0]],[[1,1,20]],[[0,0,0]],[[0,0,0]],[[2,0,0]],[[3,0,0]],[[1,3,7]]] := by
  rw [trial.replay checked]
  rfl
end P143

namespace P144
/- 3.21/5 · 191:31 · Obligations.Audit.BookSecurityGaps.afterHold
Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Окончание паузы и остаток к выдаче
Сарбаш о платеже по окончании приостановления при отсутствии оснований для отказа. Граница дана точным моментом.
Правомерное начало в 33.2, предел в 41.0. Квитанция банка дня 41, если есть, относится к вызову 17. Ветка с последним моментом 4 делает документы просроченными.
Поля фактов · cut:день;paid:платёж;limitSlot:последний момент
Поля ведомости · route:0 исчерпано 2 пауза 3 отказ 5 выплатить;nowDue:платить сейчас;deferred:ещё удержано
В 41.0 банк обязан продолжить исполнение. При уплате 9 остаётся 8. Полная и избыточная уплаты не создают нового долга. Пропуск срока предъявления сохраняет отказ.
Разница между командами выплатить после паузы и общей процедурой существенна даже при совпадении остатка. Возврат лишней единицы не решён. -/
def docketKey : String := "Гарантия 100 банка 2 принципалу 1 в пользу 3, валюта 7. Вызов 17 на 20 при лимите 17. Событие 11, приложение 8. Комплект отправлен в день 30, завершён у банка в день 32. Обычная проверка до дня 37 · Окончание паузы и остаток к выдаче"

def inputs : List Input :=
  [hearing docketKey [0,5] 41 42 0,
   hearing docketKey [0,5] 40 42 0,
   hearing docketKey [0,5] 42 42 0,
   hearing docketKey [9,5] 42 42 0,
   hearing docketKey [17,5] 42 42 0,
   hearing docketKey [18,5] 42 42 0,
   hearing docketKey [0,4] 41 42 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let limitSlot := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let f := BookReviewCuts.file (some true) true .linked .dispatch (some limitSlot) none
  let file := if paid==0 then f else {f with caseData := {f.caseData with receipts := [BookPauseCuts.cash paid]}}
  match handle file BookPauseCuts.hold ⟨cut,0⟩ with
  | .ok (some r) =>
    let v := disposition r.review r.suspension
    match v with
    | .payAfterHold ⟨2,3,.perform ⟨.money 7,n⟩⟩ => one [routeCode v,n,0]
    | .suspended ⟨2,3,.perform ⟨.money 7,n⟩⟩ ⟨41,0⟩ => one [routeCode v,0,n]
    | _ => one [routeCode v,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let limitSlot := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if limitSlot<5 then one [3,0,0] else if cut<41 then one [2,0,17] else
  one [5*bit (paid<17),17-paid,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [route,nowDue,deferred] =>
    nowDue*deferred==0 && (route==3 || nowDue+deferred+min 17 paid==17)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[5,17,0]],[[2,0,17]],[[5,17,0]],[[5,8,0]],[[0,0,0]],[[0,0,0]],[[3,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P144

end Obligations.Audit.Trial272.Suspension
