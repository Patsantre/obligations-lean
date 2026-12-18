import Audit.Trial272.Kernel
import Audit.BookFXPolicy
import Audit.BookMediumReadings
import Audit.BookMediumRule

namespace Obligations.Audit.Trial272.Currency
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open CurrencyClause CurrencyPayment
def rates (published : Bool) : Evidence :=
  ⟨fun _ n => if published then .centralBank (if n == 8 then ⟨2,1,by decide,by decide⟩ else ⟨3,1,by decide,by decide⟩) else .missing,
    fun _ _ _ => .proven ⟨4,1,by decide,by decide⟩⟩

def termsFor (n : Nat) : Sale Nat Nat Price := ⟨20,10,7,⟨n,.rubles⟩⟩
def showClaim : Option (Except CurrencyClause.Issue (Option (Obligation Nat Amount))) → Outcomes
  | none => one [3,0,0,0,0]
  | some (.error _) => one [2,0,0,0,0]
  | some (.ok none) => one [0,0,0,0,0]
  | some (.ok (some x)) => match x.content with
    | .perform a => one [1,if a.medium == .rubles then 1 else 2,a.minorUnits,x.debtor,x.creditor]
    | _ => []

namespace P043
/- 2.11/1 · 74:11 · Obligations.Audit.BookMedium.rubles
Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Рублёвая цена за вычетом платежа
Сарбаш, совпадают единица долга и единица платежа.
Исходно 100. Ранее внесено от 0 до 100, иных компонентов нет. Котировка постороннего X дана для проверки независимости.
Поля фактов · paid:уплачено;cut:дата;known:есть курс
Поля ведомости · status:0 закрыто 1 требование 2 сведений мало 3 трактовка открыта;medium:1 рубли 2 X;amount:сумма;debtor:кто платит;creditor:получатель
При полной оплате исчезает само требование. Публикация и изменение чужого курса не затрагивают рубли.
Переплата исключена. Платёж относится только к цене 7. -/
def docketKey : String := "Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Рублёвая цена за вычетом платежа"

def inputs : List Input :=
  [hearing docketKey [30,1] 8 20 0,
   hearing docketKey [100,1] 8 20 0,
   hearing docketKey [0,1] 8 20 0,
   hearing docketKey [30,1] 9 20 0,
   hearing docketKey [30,0] 8 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let known := ev.history.2.getD 1 0
  let cut := ev.cut.day
  showClaim (some (BookMedium.request (termsFor 100) (rates (on known)) .rubles (100-paid) cut))

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  if paid == 100 then one [0,0,0,0,0] else one [1,1,100-paid,10,20]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [status,medium,amount,_,_] =>
    amount+paid == 100 && medium == status && status ≤ 1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,70,10,20]],[[0,0,0,0,0]],[[1,1,100,10,20]],[[1,1,70,10,20]],[[1,1,70,10,20]]] := by
  rw [trial.replay checked]
  rfl
end P043

namespace P044
/- 2.11/2 · 74:32 · Obligations.Audit.BookFX.defaults
Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Рублёвый эквивалент 30 единиц X
Сарбаш, по умолчанию официальный курс дня платежа.
Возможна особая дата 8 или иной установленный источник. Когда требуемого курса нет, сумма остаётся открытой.
Поля фактов · day:платёж;known:официальный известен;fixed:дата 8;special:иной источник
Поля ведомости · ok:сумма устанавливается;factor:курс;rub:рублёвое требование;gap:пробел
Сдвиг оплаты без особого условия меняет сумму с 60 на 90. Условие о дате возвращает 60. При специальном источнике отсутствие официальной публикации несущественно.
Нулевые числовые поля при пробеле не означают прощение долга. Округление не требуется. -/
def docketKey : String := "Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Рублёвый эквивалент 30 единиц X"

def inputs : List Input :=
  [hearing docketKey [8,1,0,0] 20 20 0,
   hearing docketKey [9,1,0,0] 20 20 0,
   hearing docketKey [9,0,0,0] 20 20 0,
   hearing docketKey [9,1,1,0] 20 20 0,
   hearing docketKey [9,1,0,1] 20 20 0,
   hearing docketKey [9,0,0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let known := ev.history.2.getD 1 0
  let fixed := ev.history.2.getD 2 0
  let special := ev.history.2.getD 3 0
  let p : BookFX.Policy := ⟨if on special then .byLaw else .official,fun d => if on fixed then 8 else d⟩
  match BookFX.select p (rates (on known)) (.foreignCurrency "X") day with
  | none => one [0,0,0,1]
  | some r => match (Nominal.whole 30).quote r .exact with
    | .ok n => one [1,r.paymentUnits,n,0]
    | _ => []

def separate (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let known := ev.history.2.getD 1 0
  let fixed := ev.history.2.getD 2 0
  let special := ev.history.2.getD 3 0
  if on special then one [1,4,120,0] else if known == 0 then one [0,0,0,1]
  else if day == 9 && fixed == 0 then one [1,3,90,0] else one [1,2,60,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ok,factor,rub,gap] =>
    ok+gap == 1 && rub == 30*factor && ok == bit (factor>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,60,0]],[[1,3,90,0]],[[0,0,0,1]],[[1,2,60,0]],[[1,4,120,0]],[[1,4,120,0]]] := by
  rw [trial.replay checked]
  rfl
end P044

namespace P045
/- 2.11/3 · 75:36 · Obligations.Audit.BookMedium.direct
Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Прямая уплата цены в X
0 — Сарбаш. 1 — поздняя трактовка в проекте с запасным расчётом для недействительного условия.
День 8. Статус валютной оговорки 1 разрешение, 0 не установлен, 2 недействительна при сохранении неисполненного договора. Запрошен остаток n.
Поля фактов · permission:статус;n:остаток;mode:трактовка
Поля ведомости · status:0 закрыто 1 требование 2 сведений мало 3 трактовка открыта;medium:1 рубли 2 X;amount:сумма;debtor:кто платит;creditor:получатель
При разрешении нет пересчёта. Неустановленная допустимость оставляет вопрос открытым. Запасной рублёвый ответ для недействительного условия указан только в позднем режиме.
Законность валютной операции не устанавливается этим опытом. -/
def docketKey : String := "Покупатель 10 должен продавцу 20 цену за вещь 7. Единицы младшие. Для учебного X котировка 2 в день 8, 3 в день 9. Специальный источник даёт 4. Цифры условны · Прямая уплата цены в X"

def inputs : List Input :=
  [hearing docketKey [1,30] 8 8 0,
   hearing docketKey [0,30] 8 8 0,
   hearing docketKey [2,30] 8 8 0,
   hearing docketKey [2,30] 8 8 1,
   hearing docketKey [1,30] 8 8 1,
   hearing docketKey [1,0] 8 8 0,
   hearing docketKey [0,0] 8 8 0]

def actual (ev : Input) : Outcomes :=
  let permission := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let mode := ev.reading
  let t := Clause.foreignPayment "X" (match permission with | 1 => .permittedByLaw | 2 => .invalidButContractSurvivesUnperformed | _ => .undetermined) {}
  showClaim (BookMedium.answer (if on mode then .plenum54 else .sarbash) (termsFor n) (rates true) t n 8)

def separate (ev : Input) : Outcomes :=
  let permission := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let mode := ev.reading
  if n == 0 then one [0,0,0,0,0] else if permission == 1 then one [1,2,n,10,20]
  else if permission == 0 then one [2,0,0,0,0] else if mode == 0 then one [3,0,0,0,0] else one [1,1,n*2,10,20]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,medium,amount,debtor,creditor] =>
    if status == 1 then amount > 0 && debtor == 10 && creditor == 20 && medium > 0 else medium+amount+debtor+creditor == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,30,10,20]],[[2,0,0,0,0]],[[3,0,0,0,0]],[[1,1,60,10,20]],[[1,2,30,10,20]],[[0,0,0,0,0]],[[0,0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P045

end Obligations.Audit.Trial272.Currency
