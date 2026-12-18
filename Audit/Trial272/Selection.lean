import Audit.Trial272.Kernel
import Audit.BookSlotHolder
import Audit.BookStartCourse
import Audit.BookStartPresumption

namespace Obligations.Audit.Trial272.Selection
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ChoiceOfPerformance ChoiceTiming
def person : Holder → Nat
  | .debtor => 10
  | .creditor => 20
  | .thirdParty => 30
def action (code day : Nat) : Form :=
  match code with
  | 1 => .notice .creditor (.received day)
  | 2 => .byPerformance day
  | 3 => .notice .debtor (.received day)
  | _ => .notice .thirdParty (.received day)
def choose (h : Holder) (f : Form) (selected day : Nat) (last : Nat) :=
  let a := BookSlot.terms h
  let lim : Deadline a.holder := .prescribed (.fixed ⟨last,last,Nat.le_refl _⟩)
  let event : Event Bool := ⟨f,selected==7⟩
  let result := event.election (BookSlot.terms h) lim {} 2 20
  let owed := result.elim 0 (fun e => if e.selected then 7 else 8)
  one [person (lim.holderOn {} day),bit result.isSome,owed]

namespace P053
/- 2.16/1 · 86:28 · Obligations.Audit.BookSlot.after_deadline
Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Пропуск выбора должником
Сарбаш о переходе к кредитору права потребовать одно из предоставлений.
Доступны 7 и 8. Действия 1 заявление кредитора, 2 фактическое исполнение должником, 3 заявление должника, 4 заявление третьего 30.
Поля фактов · day:день;act:действие;thing:предмет
Поля ведомости · holder:кто вправе выбрать;ok:выбор состоялся;item:что определено
После дня 8 требование кредитора фиксирует вещь. В сам день 8 это действие ещё не определяет предмет. Позднее исполнение должника права выбора не возвращает.
Оценён первый акт. Принятие стороной иного исполнения отдельно не рассматривается. -/
def docketKey : String := "Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Пропуск выбора должником"

def inputs : List Input :=
  [hearing docketKey [9,1,7] 20 20 0,
   hearing docketKey [8,1,7] 20 20 0,
   hearing docketKey [8,3,7] 20 20 0,
   hearing docketKey [9,3,7] 20 20 0,
   hearing docketKey [9,2,7] 20 20 0,
   hearing docketKey [9,1,8] 20 20 0,
   hearing docketKey [7,2,7] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let act := ev.history.2.getD 1 0
  let thing := ev.history.2.getD 2 0
  choose .debtor (action act day) thing day 8

def separate (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let act := ev.history.2.getD 1 0
  let thing := ev.history.2.getD 2 0
  let pass := if day ≥ 9 then act == 1 else act == 2 || act == 3
  one [if day ≥ 9 then 20 else 10,bit pass,thing*bit pass]

def balance (ev : Input) (sheet : Record) : Bool :=
  let thing := ev.history.2.getD 2 0
  match sheet with
  | [holder,ok,item] =>
    item==ok*thing && (holder==10 || holder==20)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[20,1,7]],[[10,0,0]],[[10,1,7]],[[20,0,0]],[[20,0,0]],[[20,1,8]],[[10,1,7]]] := by
  rw [trial.replay checked]
  rfl
end P053

namespace P054
/- 2.16/2 · 87:34 · Obligations.Audit.BookSlot.after_deadline
Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Пропуск выбора кредитором или назначенным третьим
Сарбаш о праве должника исполнить после бездействия выбирающего лица.
Доступны 7 и 8. Действия 1 заявление кредитора, 2 фактическое исполнение должником, 3 заявление должника, 4 заявление третьего 30. Изначально выбирает лицо 20 или 30.
Поля фактов · first:изначально;day:день;act:действие;thing:предмет
Поля ведомости · holder:кто вправе выбрать;ok:выбор состоялся;item:что определено
С дня 9 должник вправе исполнить по своему выбору. После пропуска срока одним из двух других лиц одного извещения должника недостаточно.
Вопрос о дальнейшем понуждении при неудачном выборе не решается. -/
def docketKey : String := "Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Пропуск выбора кредитором или назначенным третьим"

def inputs : List Input :=
  [hearing docketKey [20,9,2,7] 20 20 0,
   hearing docketKey [20,9,3,7] 20 20 0,
   hearing docketKey [20,8,2,7] 20 20 0,
   hearing docketKey [20,8,1,7] 20 20 0,
   hearing docketKey [20,9,1,7] 20 20 0,
   hearing docketKey [30,9,2,7] 20 20 0,
   hearing docketKey [30,8,2,7] 20 20 0,
   hearing docketKey [30,8,4,7] 20 20 0,
   hearing docketKey [30,9,2,8] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let first := ev.history.2.getD 0 0
  let day := ev.history.2.getD 1 0
  let act := ev.history.2.getD 2 0
  let thing := ev.history.2.getD 3 0
  choose (if first == 20 then .creditor else .thirdParty) (action act day) thing day 8

def separate (ev : Input) : Outcomes :=
  let first := ev.history.2.getD 0 0
  let day := ev.history.2.getD 1 0
  let act := ev.history.2.getD 2 0
  let thing := ev.history.2.getD 3 0
  let code := if day > 8 then 2 else if first == 20 then 1 else 4
  one [if day > 8 then 10 else first,bit (code==act),if code==act then thing else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let act := ev.history.2.getD 2 0
  let thing := ev.history.2.getD 3 0
  match sheet with
  | [holder,ok,item] =>
    item == ok*thing && (holder != 10 || ok==bit (act==2))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[10,1,7]],[[10,0,0]],[[20,0,0]],[[20,1,7]],[[10,0,0]],[[10,1,7]],[[30,0,0]],[[30,1,7]],[[10,1,8]]] := by
  rw [trial.replay checked]
  rfl
end P054

namespace P055
/- 2.17/1 · 88:11 · Obligations.Audit.BookStart.after_start
Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Начата ли замена платежа ремонтом и возвращается ли главное требование
Предел основного требования по Сарбашу. 0 начало в срок, 1 допустимо и позднее начало. Это разные реконструкции.
Возможны отсутствие начала 0 или фактическое начало в дни 8 и 9. При получении результат принят в день 12. Включена только замена, соответствующая условиям.
Поля фактов · start:начато;done:результат принят;cut:дата;mode:политика
Поля ведомости · canClaim:можно требовать основное;running:заменяют;ended:завершено;waiting:ожидание
Учитываемое начало блокирует требование основного, завершение требует получения результата. В день 9 при позднем начале ответы трактовок расходятся.
Конкретная судьба прерванной замены и позднего начала не выведена из книги. -/
def docketKey : String := "Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Начата ли замена платежа ремонтом и возвращается ли главное требование"

def inputs : List Input :=
  [hearing docketKey [8,1] 9 20 0,
   hearing docketKey [9,1] 9 20 0,
   hearing docketKey [9,1] 9 20 1,
   hearing docketKey [8,1] 12 20 0,
   hearing docketKey [8,0] 12 20 0,
   hearing docketKey [0,0] 12 20 0,
   hearing docketKey [0,0] 8 20 0,
   hearing docketKey [8,1] 8 20 0,
   hearing docketKey [8,0] 9 20 0]

def course (b : Nat) (done : Bool) : BookStart.Course :=
  if h : 2 ≤ b ∧ b ≤ 12 then
    ⟨2,8,some b,if done then some 12 else none,by decide, by intro k e; cases e; exact h.1,by
        intro k e
        split at e
        · cases e; exact ⟨b,rfl,h.2⟩
        · cases e⟩
  else ⟨2,8,none,none,by decide,by simp,by simp⟩

def actual (ev : Input) : Outcomes :=
  let start := ev.history.2.getD 0 0
  let done := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let mode := ev.reading
  let c := course start (on done)
  let r := if mode == 0 then BookStart.Policy.byDeadline else .lateAllowed
  let s := BookStart.state c r cut
  one [bit (s == .claimMain),bit (s == .replacing),bit (s == .discharged),bit (s == .waiting)]

def separate (ev : Input) : Outcomes :=
  let start := ev.history.2.getD 0 0
  let done := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let mode := ev.reading
  if start > 0 && start ≤ cut && (mode == 1 || start ≤ 8) then
    if done == 1 && cut ≥ 12 then one [0,0,1,0] else one [0,1,0,0]
  else if cut > 8 then one [1,0,0,0] else one [0,0,0,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let done := ev.history.2.getD 1 0
  let cut := ev.cut.day
  match sheet with
  | [canClaim,running,ended,waiting] =>
    canClaim+running+ended+waiting == 1 && ended ≤ done && (canClaim==0 || cut>8)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,0,0]],[[1,0,0,0]],[[0,1,0,0]],[[0,0,1,0]],[[0,1,0,0]],[[1,0,0,0]],[[0,0,0,1]],[[0,1,0,0]],[[0,1,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem noReturn (c : BookStart.Course) (r : BookStart.Policy) (k : Nat)
    (v : BookStart.begun c r k = true) (d : Nat) (le : k ≤ d) :
    BookStart.state c r d ≠ .claimMain := BookStart.after_start c r k v d le
end P055

namespace P056
/- 2.17/2 · 88:33 · Obligations.Audit.BookStart.presumption
Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Какие требования сохраняются при неопределённости вида обязательства
Сарбаш, презумпция для нескольких предоставлений после бездействия.
Истёк срок, стороны бездействовали. Основное 100, второе ремонт. Тип текста 0 несколько без разграничения, 1 альтернативное, 2 факультативное, 3 одно с особыми средствами. Запрос 0 деньги, 1 ремонт.
Поля фактов · typeId:условие;ask:запрос
Поля ведомости · cash:можно деньги;service:можно ремонт;amount:размер по денежному запросу;yes:запрос допустим
При нескольких неопределённых предоставлениях кредитор может выбрать ремонт. При факультативности основной платёж остаётся единственным предметом требования.
Две возможности не суммируются. Установление вида договорного текста находится за пределами расчёта. -/
def docketKey : String := "Должник 10, кредитор 20. Обязательство существует с дня 2. Исходный срок выбора или исполнения истекает в конце дня 8. Более ранних выборов нет · Какие требования сохраняются при неопределённости вида обязательства"

def inputs : List Input :=
  [hearing docketKey [0,1] 20 20 0,
   hearing docketKey [2,1] 20 20 0,
   hearing docketKey [3,1] 20 20 0,
   hearing docketKey [1,1] 20 20 0,
   hearing docketKey [0,0] 20 20 0,
   hearing docketKey [2,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let typeId := ev.history.2.getD 0 0
  let ask := ev.history.2.getD 1 0
  let q : BookStart.Terms := match typeId with | 0 => .severalUnresolved | 1 => .confirmedAlternative | 2 => .confirmedFacultative | _ => .oneWithRemedies
  let second := match BookStart.classify q with | .severalPerformances => true | _ => false
  one [1,bit second,if on ask then 0 else 100,bit (!on ask || second)]

def separate (ev : Input) : Outcomes :=
  let typeId := ev.history.2.getD 0 0
  let ask := ev.history.2.getD 1 0
  let two := bit (typeId ≤ 1)
  one [1,two,(1-ask)*100,max two (1-ask)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let ask := ev.history.2.getD 1 0
  match sheet with
  | [cash,service,amount,yes] =>
    cash==1 && yes == bit (ask == 0 || service == 1) && (amount==0 || ask==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0,1]],[[1,0,0,0]],[[1,0,0,0]],[[1,1,0,1]],[[1,1,100,1]],[[1,0,100,1]]] := by
  rw [trial.replay checked]
  rfl

theorem choices (f : BookElection.File Nat) (q : BookStart.Terms) :
    BookStart.claim f q (BookElection.pair f).substitute ↔
    q = .severalUnresolved ∨ q = .confirmedAlternative := BookStart.additional f q
end P056

end Obligations.Audit.Trial272.Selection
