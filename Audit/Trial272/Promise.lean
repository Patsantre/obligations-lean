import Audit.Trial272.Kernel
import Audit.BookPromiseAmount
import Audit.BookPromiseFinal
import Audit.BookPromisePaper
import Audit.BookPromiseReview
import Audit.BookPromiseTests

namespace Obligations.Audit.Trial272.Promise
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee
def instrument := BookBank.document (BookCashBankTests.L BookCashBankTests.over)
def cashCall (g : Terms String String) :=
  g.claim {sentOn := some 12} (BookPromise.call (.money "RUB")) 16
def mediumOf (x : Nat) : Medium := match x with
  | 0 => .oral
  | 1 => .paper
  | _ => .electronic

namespace P119
/- 3.13/1 · 169:8 · Obligations.Audit.BookPromise.evaluates
Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Меняющаяся формула банковского лимита и выплата по вызову
Сарбаш об определимости суммы. Формулу с наблюдением и сменой даты задаёт текст вымышленной гарантии.
До дня 16 предел 300, далее 400 с вычетом принятого по поставке. Если измерение отсутствует, рассматривается отдельное условное восполнение по тому же источнику.
Поля фактов · accepted:принято;feed:есть запись;substitute:гипотетическое значение;cut:день
Поля ведомости · resolved:определено;due:банк фонду;hyp:если восполнить
В день 16 при поставке 80 банк должен 320. Без измерения размер открыт, при 400 и выше ноль установлен. До переключения источник не влияет.
Значение после восполнения не подставлено в действительное требование. Проверяется одна явно заданная формула. -/
def docketKey : String := "Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Меняющаяся формула банковского лимита и выплата по вызову"

def inputs : List Input :=
  [hearing docketKey [80,1,20] 16 16 0,
   hearing docketKey [80,0,20] 16 16 0,
   hearing docketKey [80,0,100] 16 16 0,
   hearing docketKey [80,0,20] 15 16 0,
   hearing docketKey [400,1,20] 16 16 0,
   hearing docketKey [500,1,20] 16 16 0,
   hearing docketKey [80,1,90] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let accepted := ev.history.2.getD 0 0
  let feed := ev.history.2.getD 1 0
  let substitute := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let q : Quantity String := .fromDay 16 (.fixed 300) (.subtract (.fixed 400) BookPromise.source)
  let read : BookPromise.Feed String := fun k d => if on feed && k=="поставка" && d==cut then some accepted else none
  let g := {BookPromise.promise with quantity := q}
  let hyp := (q.eval (BookPromise.fill read substitute) cut).getD 9999
  match g.claim {sentOn := some 12, observed := read} (BookPromise.call (.money "RUB")) cut with
  | .ok (some ⟨"банк","фонд",.perform ⟨.money "RUB",n⟩⟩) => one [1,n,hyp]
  | .ok none => one [1,0,hyp]
  | .error .undeterminedQuantity => one [0,0,hyp]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let accepted := ev.history.2.getD 0 0
  let feed := ev.history.2.getD 1 0
  let substitute := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if cut<16 then one [1,300,300] else
  let whenKnown := 400-accepted
  one [feed,feed*whenKnown,if on feed then whenKnown else 400-substitute]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [resolved,due,hyp] =>
    hyp≤400 && (resolved==0 || due==hyp)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,320,320]],[[0,0,380]],[[0,0,300]],[[1,300,300]],[[1,0,0]],[[1,0,0]],[[1,320,320]]] := by
  rw [trial.replay checked]
  rfl
end P119

namespace P120
/- 3.13/2 · 170:20 · Obligations.Audit.BookPromise.writing
Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Форма выдачи банковского документа
Сарбаш о письменной форме, подлинности выдачи и достоверности содержания.
Отправитель и получатель поименованы. Носитель 0 устный, 1 бумага, 2 электронный. Независимо проверяем содержание и удостоверение банка.
Поля фактов · medium:носитель;clear:достоверность;auth:эмитент удостоверен
Поля ведомости · status:1 годен 2 форма 3 авторство;bank:доступно по вызову
При восстановимом и удостоверенном содержании оба письменных носителя дают 400. Нарушения формы и подлинности останавливают разные проверки.
Ноль при ошибке документа означает лишь отсутствие этого пути выдачи. Фактический способ проверки подписи не моделируется. -/
def docketKey : String := "Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Форма выдачи банковского документа"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 16 16 0,
   hearing docketKey [0,1,1] 16 16 0,
   hearing docketKey [2,1,1] 16 16 0,
   hearing docketKey [1,0,1] 16 16 0,
   hearing docketKey [2,0,1] 16 16 0,
   hearing docketKey [1,1,0] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let medium := ev.history.2.getD 0 0
  let clear := ev.history.2.getD 1 0
  let auth := ev.history.2.getD 2 0
  let d := {instrument with writing := ⟨mediumOf medium,on clear,if on auth then some "банк" else none⟩}
  match d.review with
  | .error .writing => one [2,0]
  | .error .issuerUnverified => one [3,0]
  | .ok (.independent g) =>
    match cashCall g with
    | .ok (some ⟨"банк","фонд",.perform z⟩) => one [1,z.quantity]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let medium := ev.history.2.getD 0 0
  let clear := ev.history.2.getD 1 0
  let auth := ev.history.2.getD 2 0
  if medium*clear==0 then one [2,0] else one [3-2*auth,400*auth]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,bank] =>
    bank==400*bit (status==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,400]],[[2,0]],[[1,400]],[[2,0]],[[2,0]],[[3,0]]] := by
  rw [trial.replay checked]
  rfl
end P120

namespace P121
/- 3.13/3 · 171:8 · Obligations.Audit.BookPromise.other
Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Выдача иным лицом и проверка долга на 290
Сарбаш, квалификация по правилам поручительства. Сама письменная форма соглашения об этом проверяется вторым шагом.
Заявитель назван «поручитель». Код лица 0 иное, 1 коммерческая организация, 2 банк. Предел 400. Связь с поставкой проверяется по реквизитам.
Поля фактов · issuer:вид лица;agreement:письменное соглашение;debtKey:тот же долг;residue:просрочено
Поля ведомости · route:1 поручительство 2 независимость;status:1 годно 2 форма 3 чужой 4 другой порядок;amount:с П
Для иного лица возникает лишь путь к проверке поручительства. Он даёт 290 после письменного соглашения по этому же долгу, максимум 400.
Код 4 не выражает освобождение гаранта. Независимый вызов требует отдельного рассмотрения. -/
def docketKey : String := "Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Выдача иным лицом и проверка долга на 290"

def inputs : List Input :=
  [hearing docketKey [0,1,1,290] 14 14 0,
   hearing docketKey [1,1,1,290] 14 14 0,
   hearing docketKey [2,1,1,290] 14 14 0,
   hearing docketKey [0,0,1,290] 14 14 0,
   hearing docketKey [0,1,0,290] 14 14 0,
   hearing docketKey [0,1,1,420] 14 14 0,
   hearing docketKey [0,1,1,0] 14 14 0]

def actual (ev : Input) : Outcomes :=
  let issuer := ev.history.2.getD 0 0
  let agreement := ev.history.2.getD 1 0
  let debtKey := ev.history.2.getD 2 0
  let residue := ev.history.2.getD 3 0
  let kind : Issuer := match issuer with | 0 => .other | 1 => .commercialOrganization | _ => .bank
  let d := {BookPromise.otherPaper with issuerKind := kind, secured := some (if on debtKey then "поставка" else "другое")}
  let t := {BookPromise.oral with formation := if on agreement then .writtenAgreement else .oralAgreement}
  match d.review with
  | .ok r =>
    match suretyAmount r t {BookPromise.underlying with overduePrincipal := residue} 14 [] "RUB" with
    | .ok n => one [1,1,n]
    | .error .requiresIndependentRules => one [2,4,0]
    | .error .differentInstrument => one [1,3,0]
    | .error (.suretyTerms .invalidWriting) => one [1,2,0]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let issuer := ev.history.2.getD 0 0
  let agreement := ev.history.2.getD 1 0
  let debtKey := ev.history.2.getD 2 0
  let residue := ev.history.2.getD 3 0
  if issuer>0 then one [2,4,0] else if debtKey==0 then one [1,3,0] else one [1,2-agreement,agreement*min 400 residue]

def balance (ev : Input) (sheet : Record) : Bool :=
  let residue := ev.history.2.getD 3 0
  match sheet with
  | [route,status,amount] =>
    amount≤residue && amount≤400 && (route==1 || status==4)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,290]],[[2,4,0]],[[2,4,0]],[[1,2,0]],[[1,3,0]],[[1,1,400]],[[1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P121

namespace P122
/- 3.13/4 · 172:36 · Obligations.Audit.BookPromise.review_iff
Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Реквизиты обращения фонда к банку
Сарбаш, основной профиль полного документа. Позднее восполнение имени из иных документов здесь выключено.
При неизменном вызове по очереди убирается один реквизит 1–8 или совпадают стороны 9. 10 означает, что документ выдан на другое событие.
Поля фактов · changed:номер изменённого поля
Поля ведомости · passReview:прошёл проверку;defect:1 гарант 2 дата 3 принципал 4 имя 5 долг 6 сумма 7 срок 8 событие 9 лица;amount:банк фонду
Каждому дефекту соответствует своя остановка. Чужое событие допускает документ как таковой, но не выплату по имеющемуся вызову.
Выявление фактического бенефициара по обстоятельствам выдачи относится к другому прочтению. -/
def docketKey : String := "Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Реквизиты обращения фонда к банку"

def inputs : List Input :=
  [hearing docketKey [0] 16 16 0,
   hearing docketKey [1] 16 16 0,
   hearing docketKey [2] 16 16 0,
   hearing docketKey [3] 16 16 0,
   hearing docketKey [4] 16 16 0,
   hearing docketKey [5] 16 16 0,
   hearing docketKey [6] 16 16 0,
   hearing docketKey [7] 16 16 0,
   hearing docketKey [8] 16 16 0,
   hearing docketKey [9] 16 16 0,
   hearing docketKey [10] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let changed := ev.history.2.getD 0 0
  let d := {instrument with guarantor := if changed==1 then none else instrument.guarantor, issueDate := if changed==2 then none else instrument.issueDate, principal := if changed==3 then none else if changed==9 then instrument.beneficiary else instrument.principal, beneficiary := if changed==4 then none else instrument.beneficiary, secured := if changed==5 then none else instrument.secured, quantity := if changed==6 then none else instrument.quantity, validity := if changed==7 then none else instrument.validity, callEvent := if changed==8 then none else if changed==10 then some "брак" else instrument.callEvent}
  match d.review with
  | .error e =>
    let why := match e with
      | .issuerUnknown => 1
      | .issueDate => 2
      | .principal => 3
      | .beneficiary => 4
      | .securedDuty => 5
      | .quantityClause => 6
      | .duration => 7
      | .callEvent => 8
      | .partiesCoincide => 9
      | _ => 99
    one [0,why,0]
  | .ok (.independent g) =>
    match cashCall g with
    | .ok (some ⟨"банк","фонд",.perform z⟩) => one [1,0,z.quantity]
    | .ok none => one [1,0,0]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let changed := ev.history.2.getD 0 0
  let complete := changed==0 || changed==10
  one [bit complete,if complete then 0 else changed,400*bit (changed==0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [passReview,defect,amount] =>
    passReview==bit (defect==0) && amount≤400*passReview
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,400]],[[0,1,0]],[[0,2,0]],[[0,3,0]],[[0,4,0]],[[0,5,0]],[[0,6,0]],[[0,7,0]],[[0,8,0]],[[0,9,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P122

namespace P123
/- 3.13/5 · 174:39 · Obligations.Audit.BookPromise.goods
Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Зерно, деньги и ценные бумаги в требовании фонда
Сарбаш. Возможность обычного порядка для неденежного предмета требует самостоятельной оценки.
Предмет 0 рубли, 1 зерно, 2 акции А, 3 облигации Б. Вызов на 500 тех же единиц, предел 400. При несовпадении предъявлены рубли.
Поля фактов · asset:предмет;ordinary:обычный порядок годится;same:совпадают предметы
Поля ведомости · status:1 исполнить 2 нужна адаптация 3 отказ;kind:предмет передачи;qty:единиц
Гарант передаёт именно 400 единиц согласованного предмета. При невозможности обычных правил зерно требует адаптации, при чужом предмете вызов не проходит.
Условия адаптации не установлены автором для любого предмета. При статусе 2 размер дальнейшего предоставления открыт. -/
def docketKey : String := "Документ «г» в пользу фонда относится к поставке. В банковском деле документ отправлен в день 12, вызов на 500 подан в день 15 · Зерно, деньги и ценные бумаги в требовании фонда"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 16 16 0,
   hearing docketKey [1,0,1] 16 16 0,
   hearing docketKey [0,0,1] 16 16 0,
   hearing docketKey [2,1,1] 16 16 0,
   hearing docketKey [3,1,1] 16 16 0,
   hearing docketKey [1,1,0] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let ordinary := ev.history.2.getD 1 0
  let same := ev.history.2.getD 2 0
  let a : Subject String := match asset with | 0 => .money "RUB" | 1 => .genericGoods "зерно" | 2 => .shares "А" | _ => .bonds "Б"
  let g := {BookPromise.promise with subject := a}
  let q := BookPromise.call (if on same then a else .money "RUB")
  match g.claim {sentOn := some 12, ordinaryNoncashRules := on ordinary} q 16 with
  | .ok (some ⟨"банк","фонд",.perform z⟩) => one [1,if z.subject==a then asset else 99,z.quantity]
  | .error .performanceNeedsAdaptation => one [2,asset,0]
  | .ok none => one [3,asset,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let ordinary := ev.history.2.getD 1 0
  let same := ev.history.2.getD 2 0
  if asset>0 && same==0 then one [3,asset,0] else if asset* (1-ordinary)>0 then one [2,asset,0] else one [1,asset,400]

def balance (ev : Input) (sheet : Record) : Bool :=
  let asset := ev.history.2.getD 0 0
  match sheet with
  | [status,kind,qty] =>
    kind==asset && qty==400*bit (status==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,400]],[[2,1,0]],[[1,0,400]],[[1,2,400]],[[1,3,400]],[[3,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P123

end Obligations.Audit.Trial272.Promise
