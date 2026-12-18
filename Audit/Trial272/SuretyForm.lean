import Audit.Trial272.Kernel
import Audit.BookGuarantorForm
import Audit.BookGuarantorTests

namespace Obligations.Audit.Trial272.SuretyForm
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety BookGuarantor
def checkAmount (t : Terms Nat Nat) (ds : List (Debt Nat Nat)) (day : Nat) :=
  match t.amount day ds [] with
  | .ok n => one [1,n,0]
  | .error .invalidWriting => one [0,0,1]
  | .error .statutoryFactsMissing => one [0,0,2]
  | .error .unidentifiedDebt => one [0,0,3]
  | .error .partiesCoincide => one [0,0,4]
  | .error .unsupportedBlanket => one [0,0,5]
  | .error .noAgreement => one [0,0,6]
  | _ => []

namespace P095
/- 3.6/1 · 135:34 · Obligations.Audit.BookGuarantor.form_iff
Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Письменное поручительство за долг 7
Сарбаш о раздельном договоре с кредитором. Проверки заключения по модели.
Только долг 7. Путь 1 подписанный документ, 2 принятая письменная оферта, 3 устное, 0 не согласовано. В отрицательном контроле кандидат в поручители совпадает со стороной. Причины 1 форма, 2 факты закона, 3 предмет, 4 совпадение лиц, 5 общее покрытие, 6 нет соглашения.
Поля фактов · form:путь;identity:поручитель;fixed:определён долг
Поля ведомости · ok:приемлемо;exposure:доступная сумма;cause:причина отклонения
Два письменных пути дают 70. Устное соглашение, отсутствие определимости и совпадение сторон различаются по причине отказа.
Указанный дефект препятствует этому поручительству, без вывода об основном долге. -/
def docketKey : String := "Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Письменное поручительство за долг 7"

def inputs : List Input :=
  [hearing docketKey [1,2,1] 20 20 0,
   hearing docketKey [2,2,1] 20 20 0,
   hearing docketKey [0,2,1] 20 20 0,
   hearing docketKey [3,2,1] 20 20 0,
   hearing docketKey [1,0,1] 20 20 0,
   hearing docketKey [1,1,1] 20 20 0,
   hearing docketKey [1,2,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let form := ev.history.2.getD 0 0
  let identity := ev.history.2.getD 1 0
  let fixed := ev.history.2.getD 2 0
  let way : Surety.Formation := match form with | 0 => .notAgreed | 1 => .writtenAgreement | 2 => .writtenOfferAccepted | _ => .oralAgreement
  let t := {general with formation := way,surety := identity,scope := if on fixed then .specified 7 else .undetermined}
  checkAmount t [oldDebt] ev.cut.day

def separate (ev : Input) : Outcomes :=
  let form := ev.history.2.getD 0 0
  let identity := ev.history.2.getD 1 0
  let fixed := ev.history.2.getD 2 0
  if identity < 2 then one [0,0,4] else if form==0 then one [0,0,6]
  else if form==3 then one [0,0,1] else if fixed==0 then one [0,0,3] else one [1,70,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ok,exposure,cause] =>
    ok == bit (cause==0) && (ok==1 || exposure==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,70,0]],[[1,70,0]],[[0,0,6]],[[0,0,1]],[[0,0,4]],[[0,0,4]],[[0,0,3]]] := by
  rw [trial.replay checked]
  rfl
end P095

namespace P096
/- 3.6/2 · 138:19 · Obligations.Audit.BookGuarantor.form_iff
Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Поручительство в силу закона
Сарбаш, отдельная законная ветвь. Состав фактов закона подаётся в модель как установленный признак.
Предпринимательского соглашения нет, лимита нет. 0 конкретный 7, 1 все долги по закону, 2 предмет не определён. Причины 1 форма, 2 факты закона, 3 предмет, 4 совпадение лиц, 5 общее покрытие, 6 нет соглашения.
Поля фактов · facts:факты закона;rangeId:объём;identity:поручитель
Поля ведомости · ok:приемлемо;exposure:доступная сумма;cause:причина отклонения
Законное основание позволяет отделить вопрос формы сделки. В пределах модели общая законная ветвь доступна при установленных фактах, определимость остаётся необходимой.
Нет вывода о наличии конкретного законного состава. Проверяется следствие входного признака. -/
def docketKey : String := "Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Поручительство в силу закона"

def inputs : List Input :=
  [hearing docketKey [1,0,2] 20 20 0,
   hearing docketKey [0,0,2] 20 20 0,
   hearing docketKey [1,1,2] 20 20 0,
   hearing docketKey [1,2,2] 20 20 0,
   hearing docketKey [1,0,1] 20 20 0,
   hearing docketKey [0,1,2] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let facts := ev.history.2.getD 0 0
  let rangeId := ev.history.2.getD 1 0
  let identity := ev.history.2.getD 2 0
  let s : Scope Nat := if rangeId==2 then .undetermined else if rangeId==1 then .allExistingAndFuture else .specified 7
  let t := {general with surety := identity,formation := .byLaw (on facts),scope := s,business := false,totalPaymentLimit := none}
  checkAmount t [oldDebt,newDebt] ev.cut.day

def separate (ev : Input) : Outcomes :=
  let facts := ev.history.2.getD 0 0
  let rangeId := ev.history.2.getD 1 0
  let identity := ev.history.2.getD 2 0
  if identity != 2 then one [0,0,4] else if facts==0 then one [0,0,2] else if rangeId==2 then one [0,0,3]
  else one [1,70+80*rangeId,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ok,exposure,cause] =>
    ok == bit (cause==0) && (ok==1 || exposure==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,70,0]],[[0,0,2]],[[1,150,0]],[[0,0,3]],[[0,0,4]],[[0,0,2]]] := by
  rw [trial.replay checked]
  rfl
end P096

namespace P097
/- 3.6/3 · 139:14 · Obligations.Audit.BookGuarantor.selection
Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Отбор долга по номеру, должнику и кредитору
Сарбаш, определимость обеспеченного обязательства.
Поручительство касается 7, либо всех обязательств указанных сторон при лимите 90. Одна проверяемая запись на 70 с заданными ключами. Все кандидатуры различны.
Поля фактов · key:долг;d:должник;c:кредитор;blanket:все
Поля ведомости · covered:подходит;amount:сумма;against:адресат
Даже при совпадении суммы и номера несовпадение любой стороны снимает покрытие. Общая оговорка расширяет только перечень долгов этих сторон.
Вариант 8 здесь альтернативная запись на те же 70 для проверки ключа, не второй долг портфеля на 80. -/
def docketKey : String := "Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Отбор долга по номеру, должнику и кредитору"

def inputs : List Input :=
  [hearing docketKey [7,0,1,0] 20 20 0,
   hearing docketKey [8,0,1,0] 20 20 0,
   hearing docketKey [7,3,1,0] 20 20 0,
   hearing docketKey [7,0,4,0] 20 20 0,
   hearing docketKey [8,0,1,1] 20 20 0,
   hearing docketKey [8,0,4,1] 20 20 0,
   hearing docketKey [7,0,1,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let key := ev.history.2.getD 0 0
  let d := ev.history.2.getD 1 0
  let c := ev.history.2.getD 2 0
  let blanket := ev.history.2.getD 3 0
  let t := if on blanket then general else {general with scope := .specified 7}
  let debt : Debt Nat Nat := ⟨key,d,c,70,{},{}⟩
  match t.amount ev.cut.day [debt] [] with
  | .ok n => one [bit (t.selects key d c),n,if n>0 then t.surety else 0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let key := ev.history.2.getD 0 0
  let d := ev.history.2.getD 1 0
  let c := ev.history.2.getD 2 0
  let blanket := ev.history.2.getD 3 0
  let yes := bit (d==0 && c==1 && (key==7 || blanket==1))
  one [yes,70*yes,2*yes]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [covered,amount,against] =>
    amount==70*covered && against==2*covered
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,70,2]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[1,70,2]],[[0,0,0]],[[1,70,2]]] := by
  rw [trial.replay checked]
  rfl
end P097

namespace P098
/- 3.7/§ · 141:6 · Obligations.Audit.BookGuarantor.writings
Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Все существующие и будущие обязательства
Сарбаш о письменной форме и общем поручительстве предпринимателя.
В портфеле 7 и 8. Акцепт письменного предложения приравнен к письменному соглашению. Код лимита 0 означает, что он не согласован. Причины 1 форма, 2 факты закона, 3 предмет, 4 совпадение лиц, 5 общее покрытие, 6 нет соглашения.
Поля фактов · written:письменно;business:предприниматель;cap:лимит
Поля ведомости · ok:приемлемо;exposure:доступная сумма;cause:причина отклонения
Письменность, статус и лимит нужны одновременно. Повышение лимита за 150 не создаёт нового долга.
Оспаривание квалификации предпринимательской деятельности не рассмотрено. -/
def docketKey : String := "Поручительство 100 от лица 2 кредитору 1 за должника 0. Основные обязательства 7 на 70 и 8 на 80 созрели. Выдача с дня 1. Иных поступлений нет · Все существующие и будущие обязательства"

def inputs : List Input :=
  [hearing docketKey [1,1,90] 20 20 0,
   hearing docketKey [0,1,90] 20 20 0,
   hearing docketKey [1,0,90] 20 20 0,
   hearing docketKey [1,1,0] 20 20 0,
   hearing docketKey [1,1,160] 20 20 0,
   hearing docketKey [1,1,80] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let written := ev.history.2.getD 0 0
  let business := ev.history.2.getD 1 0
  let cap := ev.history.2.getD 2 0
  let t := {general with formation := if on written then .writtenOfferAccepted else .oralAgreement,business := on business,totalPaymentLimit := if on cap then some cap else none}
  checkAmount t [oldDebt,newDebt] ev.cut.day

def separate (ev : Input) : Outcomes :=
  let written := ev.history.2.getD 0 0
  let business := ev.history.2.getD 1 0
  let cap := ev.history.2.getD 2 0
  if written == 0 then one [0,0,1] else if business*cap == 0 then one [0,0,5] else one [1,min cap 150,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cap := ev.history.2.getD 2 0
  match sheet with
  | [ok,exposure,cause] =>
    ok == bit (cause==0) && (ok==1 || exposure==0) && exposure ≤ cap
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,90,0]],[[0,0,1]],[[0,0,5]],[[0,0,5]],[[1,150,0]],[[1,80,0]]] := by
  rw [trial.replay checked]
  rfl
end P098

end Obligations.Audit.Trial272.SuretyForm
