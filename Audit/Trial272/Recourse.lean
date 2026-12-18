import Audit.Trial272.Kernel
import Audit.BookLossShareBurden
import Audit.BookLossShareSettlement

namespace Obligations.Audit.Trial272.Recourse
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PluralObligation Recourse BookLossShare
def thirds : Division 3 120 := Division.equal 3 40

namespace P063
/- 2.22/1 · 97:19 · Obligations.Audit.BookLossShare.full
Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Прекращение внешнего требования зачётом
Сарбаш, юридически доступный зачёт из гл. 6 действует на общий остаток.
Встречное требование принадлежит 10 против 20. Созрело, однородно, запрета нет, заявление охватывает всю сумму. Связь между доставкой и доступностью зачёта задана для этой области.
Поля фактов · amount:встречная сумма;delivery:доставлено
Поля ведомости · a:к 10;b:к 11;c:к 12;used:покрыто;active:остаток встречного
При 119 остаётся единица против каждого в пределах одного долга. При 120 освобождены все. При 125 пять единиц остаются у 10.
0 при доставке — контроль пустой суммы, без вывода о действительности заявления на ноль. -/
def docketKey : String := "Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Прекращение внешнего требования зачётом"

def inputs : List Input :=
  [hearing docketKey [120,1] 20 20 0,
   hearing docketKey [119,1] 20 20 0,
   hearing docketKey [125,1] 20 20 0,
   hearing docketKey [120,0] 20 20 0,
   hearing docketKey [60,1] 20 20 0,
   hearing docketKey [0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let delivery := ev.history.2.getD 1 0
  let (s,x) := effectiveSetoff (start 3 120) 0 (if on delivery then amount else 0)
  one [s.claimAmount 0,s.claimAmount 1,s.claimAmount 2,s.attributed 0,if on delivery then x else amount]

def separate (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let delivery := ev.history.2.getD 1 0
  let v := delivery*min 120 amount
  one [120-v,120-v,120-v,v,amount-v]

def balance (ev : Input) (sheet : Record) : Bool :=
  let amount := ev.history.2.getD 0 0
  match sheet with
  | [a,b,c,used,active] =>
    a==b && b==c && a+used==120 && used+active==amount
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,120,0]],[[1,1,1,119,0]],[[0,0,0,120,5]],[[120,120,120,0,120]],[[60,60,60,60,0]],[[120,120,120,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P063

namespace P064
/- 2.22/2 · 98:24 · Obligations.Audit.BookLossShare.conserved
Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Не получена часть регресса с должника 12
Сарбаш, потеря делится между оставшимися участниками. Целочисленный остаток не закрепляется произвольно.
Внешний долг погашен 10 полностью. Из 40, приходящихся на 12, безвозвратная часть от 0 до 40 в проверенных суммах. Неопределённость единицы показана двумя версиями.
Поля фактов · loss:не взыскано с 12
Поля ведомости · payer:бремя 10;other:бремя 11;failed:бремя 12
Чётная потеря даёт один результат, нечётная — два при неизменной общей сумме. Доля неисполнившего сокращается на точную потерю.
Вопрос о получателе единицы не закрывается усечением. Порядок при нескольких неплатёжеспособных не проверен. -/
def docketKey : String := "Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Не получена часть регресса с должника 12"

def inputs : List Input :=
  [hearing docketKey [10] 20 20 0,
   hearing docketKey [0] 20 20 0,
   hearing docketKey [1] 20 20 0,
   hearing docketKey [11] 20 20 0,
   hearing docketKey [40] 20 20 0,
   hearing docketKey [39] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let loss := ev.history.2.getD 0 0
  let options : List (Fin 3) := if loss%2 == 0 then [0] else [0,1]
  options.map fun who =>
    let b := fun i => if i == who then loss%2 else 0
    let f := burden thirds 2 loss b
    [f 0,f 1,f 2]

def separate (ev : Input) : Outcomes :=
  let loss := ev.history.2.getD 0 0
  let lo := 40+loss/2
  let hi := 40+(loss+1)/2
  if lo == hi then one [lo,lo,40-loss] else [[hi,lo,40-loss],[lo,hi,40-loss]]

def balance (ev : Input) (sheet : Record) : Bool :=
  let loss := ev.history.2.getD 0 0
  match sheet with
  | [payer,other,failed] =>
    payer+other+failed==120 && failed+loss==40 && payer ≤ other+1 && other ≤ payer+1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[45,45,30]],[[40,40,40]],[[41,40,39],[40,41,39]],[[46,45,29],[45,46,29]],[[60,60,0]],[[60,59,1],[59,60,1]]] := by
  rw [trial.replay checked]
  rfl

theorem totalCost (n : Nat) (h : n ≤ thirds.amount 2) (b : Fin 3 → Nat) (v : bonus 2 n b) :
    sumMembers 3 (burden thirds 2 n b) = 120 := conserved thirds 2 n h b v
end P064

namespace P065
/- 2.22/3 · 100:21 · Obligations.Audit.BookLossShare.form_independent
Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Регресс при зачёте и при уплате деньгами
Сарбаш, тождество внутреннего расчёта после полного исполнения. Для сравнения добавлено самостоятельное соглашение.
Форма 0 платёж, 1 зачёт. Отдельное соглашение при наличии устанавливает передачу вещи от 11. Никаких других уплат нет. Показан только путь полного исполнения одним должником.
Поля фактов · amount:предоставлено;offset:форма;agreement:особое соглашение
Поля ведомости · branch:0 ждём 1 закон 2 договор;oneDue:денежный регресс 11;twoDue:денежный регресс 12;rest:внешний остаток;cash:погашено деньгами
При смене формы внешняя сумма и режим регресса одинаковы, меняется движение денег. Соглашение вытесняет законный путь в обеих формах.
Ожидание полного покрытия не исключает иных путей регресса до погашения, в частности по позднему прочтению. -/
def docketKey : String := "Должники 10, 11 и 12. Кредитор 20, долг 7 на 120, внутренняя доля каждого 40. Плательщик 10. Индексы по порядку от 0 до 2 · Регресс при зачёте и при уплате деньгами"

def inputs : List Input :=
  [hearing docketKey [120,1,0] 20 20 0,
   hearing docketKey [120,0,0] 20 20 0,
   hearing docketKey [119,1,0] 20 20 0,
   hearing docketKey [119,0,0] 20 20 0,
   hearing docketKey [120,1,1] 20 20 0,
   hearing docketKey [120,0,1] 20 20 0,
   hearing docketKey [130,1,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let offset := ev.history.2.getD 1 0
  let agreement := ev.history.2.getD 2 0
  let a := start 3 120
  let b := if on offset then (effectiveSetoff a 0 amount).1 else a.post 0 amount
  let terms := if on agreement then some (fun i : Fin 3 => if i == 1 then [Act.transfer "вещь"] else []) else none
  let cash := if on offset then 0 else b.attributed 0
  match settle b thirds 0 .ordinary terms with
  | .pending => one [0,0,0,b.remaining,cash]
  | .agreement _ => one [2,0,0,b.remaining,cash]
  | .statutory f => one [1,(f 1).getD 0,(f 2).getD 0,b.remaining,cash]

def separate (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let offset := ev.history.2.getD 1 0
  let agreement := ev.history.2.getD 2 0
  let covered := bit (amount ≥ 120)
  let ordinary := 40*covered*(1-agreement)
  one [covered*(1+agreement),ordinary,ordinary,120-amount,(1-offset)*min 120 amount]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [branch,oneDue,twoDue,rest,cash] =>
    oneDue==twoDue && (rest==0 || branch==0) && (branch != 1 || oneDue+twoDue+40==120) && cash+rest ≤ 120
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,40,40,0,0]],[[1,40,40,0,120]],[[0,0,0,1,0]],[[0,0,0,1,119]],[[2,0,0,0,0]],[[2,0,0,0,120]],[[1,40,40,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem sameBasis (k : Nat) (p : Option (Fin 3 → List Act)) :
    settle (effectiveSetoff (start 3 120) 0 k).1 thirds 0 .ordinary p =
    settle ((start 3 120).post 0 k) thirds 0 .ordinary p :=
  form_independent _ _ _ _ _ _
end P065

end Obligations.Audit.Trial272.Recourse
