import Whole

/-!
Проверяемая часть P219 и P259. Здесь нет импорта проверяемой модели.
Валюта, ставка, интервалы, лимит и состав сделки зафиксированы в Б.5.
Запрашиваются исходные даты и суммы, затем проверяются связи полей
предложенной строки. Код дела и номер эксперимента не участвуют.
-/
namespace Whole
set_option autoImplicit false

inductive Gap where
  | unsupported | badOrder | pending | precision | overpaid
  deriving Repr, DecidableEq

abbrev Prepared := Except Gap Rule

/-- Предпринимательский статус относится к обеим сторонам. Отсутствие
сведений сохраняет обе версии. Платёж отражён в день 3. Оценка в день 4. -/
structure Interest where
  clause : Bool
  business : Option Bool
  due : Nat
  paid : Nat
  deriving Repr

namespace Interest

def versions (f : Interest) :=
  match f.business with
  | some b => [b]
  | none => [false,true]

/-- Первая графа характеризует доступное доказательство разрешения.
Выплата и остаток проверяются при уточнении статуса, а отметка видимости
в итоговом документе остаётся той же. -/
def signal (f : Interest) :=
  if f.clause then match f.business with
    | some true => 1 | some false => 0 | none => 2
  else 0

/-- В сотых единицы. Начислено за два дня по 100. К началу дня 4
применимая добавка равна 1/100 непогашенной части первой сотни. -/
def increment (f : Interest) (business : Bool) : Nat :=
  if f.clause && business && f.due < 4 then 100-f.paid else 0

def fits (f : Interest) (business : Bool) : Row → Bool
  | [flag,charged,left] =>
    flag == f.signal && left + f.paid == charged &&
      100 * charged == 20000 + f.increment business
  | _ => false

def rule (f : Interest) : Rule := ⟨f.versions,f.fits,fun r => r.get? 2⟩

def integral (f : Interest) : Bool :=
  f.versions.all fun b => f.increment b % 100 == 0

def prepare (f : Interest) : Prepared :=
  if f.due != 3 && f.due != 4 then .error .unsupported
  else if f.paid > 100 then .error .overpaid
  else if !f.integral then .error .precision
  else .ok f.rule

end Interest

/-- В третьем режиме используются только уже зафиксированные в Б.5
условия. Режим выбран во входных фактах до проверки сумм. -/
inductive Reading where
  | author | inclusive | other
  deriving Repr, DecidableEq, BEq

structure Transfer where
  basis : Nat
  opens : Nat
  due : Nat
  service : Nat
  declaration : Nat
  asOf : Nat
  known : Nat
  mode : Reading
  deriving Repr

namespace Transfer

/-- Договор и долг те же. Сообщение прежнего кредитора вручено после
уступки, заявление получено не раньше сообщения. Срок 0 означает до
востребования. Ненулевой срок здесь фактический. -/
def calendar (f : Transfer) : Bool :=
  f.basis ≤ f.opens && (f.due == 0 || f.opens ≤ f.due) &&
  6 < f.service && f.service ≤ f.declaration

/-- Запреты проверяются независимо. Отдельно исключается распоряжение
ещё не возникшим требованием, в том числе при сроке до востребования. -/
def barred (f : Transfer) : Bool :=
  f.declaration < f.opens ||
  f.service < f.basis ||
  (f.mode == .author && f.basis == f.service) ||
  (f.mode != .other && f.service < f.opens) ||
  (f.due != 0 && (f.declaration < f.due || (f.mode != .other && f.service ≤ f.due)))

/-- Необходимо исчерпать хотя бы одну границу при допустимом зачёте.
До проверки ведомости нет предположения о фактически зачтённой сумме. -/
def binds (blocked : Bool) (used newLeft activeLeft : Nat) :=
  used ≤ 40 && (if blocked then used == 0
    else used == 40 || newLeft == 0 || activeLeft == 0)

/-- Номинал 100, уплачено 10, уступлено 60, встречное требование 50.
Вызван ровно один зачёт на сумму до 40, проверяется также число проводок. -/
def ledger (available blocked : Bool) : Row → Bool
  | [met,passed,used,retained,newLeft,activeLeft,fullLeft,entries,legs] =>
    met == 1 && passed == 60 && 10 + passed + retained == 100 &&
    newLeft + used == passed && activeLeft + used == (if available then 50 else 0) &&
    fullLeft == retained + newLeft && binds (blocked || !available) used newLeft activeLeft &&
    entries == (if used == 0 then 0 else 1) && legs == 2*entries
  | _ => false

def available (f : Transfer) : Bool := decide (f.opens ≤ f.asOf)

def rule (f : Transfer) : Rule :=
  ⟨[false],fun _ => ledger f.available f.barred,fun r => r.get? 4⟩

def prepare (f : Transfer) : Prepared :=
  if !f.calendar then .error .badOrder
  else if f.declaration > f.asOf || f.asOf > f.known then .error .pending
  else .ok f.rule

end Transfer
end Whole
