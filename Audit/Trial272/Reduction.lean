import Audit.Trial272.Kernel
import Audit.BookForfeitJudgment
import Audit.BookForfeitReview

namespace Obligations.Audit.Trial272.Reduction
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Penalty BookForfeit
def awards (a : Accrued) (f : Findings) (u : MinimumUnitReading) : Outcomes :=
  let candidates := (List.range (a.amount+1)).filterMap (fun n =>
    (decideAmount a none f (some n) 0 u).toOption.map fun d =>
      [bit (f.review a.origin == .mayReduce),d.awarded,0])
  if candidates.isEmpty then one [bit (f.review a.origin == .mayReduce),0,1] else candidates

namespace P092
/- 3.5/1 · 130:42 · Obligations.Audit.BookForfeit.primary_review
Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Возможность снизить договорную неустойку
Сарбаш и условия проверки в проекте. При одной минимальной единице 0 — пробел книги, 1 — реконструкция с сохранением минимума.
Основной долг 100 и 1 процент в день за 1 либо 3 дня. Для непредпринимателя суд поставил вопрос на обсуждение. Перебраны допустимые целые решения от нуля до начисленного. Пробел 1 означает, что сумма не определена.
Поля фактов · business:предприниматель;motion:ходатайство;clear:явная несоразмерность;rare:исключительность;gain:необоснованная выгода;cut:дней;mode:единица
Поля ведомости · may:снижение доступно;award:сумма;gap:пробел
Для предпринимателя отсутствие любого из трёх дополнительных признаков закрывает путь снижения. При наличии всех признаков сумма заранее не назначена. С одной единицей нет положительной меньшей суммы.
Допуск снижения не определяет конкретную сумму. Нулевое поле при пробеле не есть взыскание нуля. -/
def docketKey : String := "Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Возможность снизить договорную неустойку"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1,1] 3 3 0,
   hearing docketKey [1,0,1,1,1] 3 3 0,
   hearing docketKey [1,1,0,1,1] 3 3 0,
   hearing docketKey [1,1,1,0,1] 3 3 0,
   hearing docketKey [1,1,1,1,0] 3 3 0,
   hearing docketKey [0,0,1,1,1] 3 3 0,
   hearing docketKey [1,1,1,1,1] 1 3 0,
   hearing docketKey [1,1,1,1,1] 1 3 1]

def actual (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let clear := ev.history.2.getD 2 0
  let rare := ev.history.2.getD 3 0
  let gain := ev.history.2.getD 4 0
  let cut := ev.cut.day
  let mode := ev.reading
  let g : Grounds := ⟨on business,on motion,on clear,on rare,on gain⟩
  let n := (Tariff.mk 0 100 none).scaledAt (100*cut) / 10000
  awards ⟨.contract,n⟩ (ordinary g) (if mode == 0 then .bookGap else .keepMinimum)

def separate (ev : Input) : Outcomes :=
  let business := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let clear := ev.history.2.getD 2 0
  let rare := ev.history.2.getD 3 0
  let gain := ev.history.2.getD 4 0
  let cut := ev.cut.day
  let mode := ev.reading
  let allow := clear==1 && (business==0 || motion*rare*gain==1)
  if !allow then one [0,cut,0] else if cut==3 then [[1,1,0],[1,2,0]]
  else one [1,mode,1-mode]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [may,award,gap] =>
    award≤cut && (gap==1 || award>0) && (may==1 || award==cut)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0],[1,2,0]],[[0,3,0]],[[0,3,0]],[[0,3,0]],[[0,3,0]],[[1,1,0],[1,2,0]],[[1,0,1]],[[1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P092

namespace P093
/- 3.5/2 · 133:37 · Obligations.Audit.BookForfeit.disputed
Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Как квалификация повышенной законной неустойки меняет доступность снижения
Сарбаш об увеличении и снижении. Неясность классификации в проекте. 0 вопрос не решён, 1 часть законная, 2 часть договорная.
Повышение в письменной сделке допустимо как в 3.4/2. Предприниматель, ясная несоразмерность. Исследуется доступность снижения по критериям, без назначения суммы. При неизвестной классификации сохраняются все совместимые ответы.
Поля фактов · motion:ходатайство;rare:исключительность;gain:выгода;mode:квалификация
Поля ведомости · may:можно снижать;need:требуется классификация;keep:нет основания
Без ходатайства оба подхода исключают снижение. При доказанных специальных условиях оба допускают его. Только в промежуточном случае нужна квалификация.
Не приписывается автору решение о природе увеличения. Альтернативы разделены полем трактовки. -/
def docketKey : String := "Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Как квалификация повышенной законной неустойки меняет доступность снижения"

def inputs : List Input :=
  [hearing docketKey [1,0,1] 20 20 0,
   hearing docketKey [0,0,1] 20 20 0,
   hearing docketKey [1,1,1] 20 20 0,
   hearing docketKey [1,1,0] 20 20 0,
   hearing docketKey [1,0,1] 20 20 1,
   hearing docketKey [1,0,1] 20 20 2,
   hearing docketKey [1,1,1] 20 20 2]

def actual (ev : Input) : Outcomes :=
  let motion := ev.history.2.getD 0 0
  let rare := ev.history.2.getD 1 0
  let gain := ev.history.2.getD 2 0
  let mode := ev.reading
  let f := ordinary ⟨true,on motion,true,on rare,on gain⟩
  let status := fun (v : Option Bool) => ({f with increasedPartTreatedAsContractual := v} : Findings).review .increasedStatute
  let r := status (if mode == 0 then none else some (mode == 2))
  let row := fun x => [bit (x == Review.mayReduce), bit (r == .classifyIncrease),bit (x == .noGround)]
  if r == .classifyIncrease then [row (status (some false)),row (status (some true))] else one (row r)

def separate (ev : Input) : Outcomes :=
  let motion := ev.history.2.getD 0 0
  let rare := ev.history.2.getD 1 0
  let gain := ev.history.2.getD 2 0
  let mode := ev.reading
  if motion==0 then one [0,0,1] else if rare*gain==1 || mode==1 then one [1,0,0]
  else if mode==2 then one [0,0,1] else [[1,1,0],[0,1,1]]

def balance (ev : Input) (sheet : Record) : Bool :=
  let motion := ev.history.2.getD 0 0
  let mode := ev.reading
  match sheet with
  | [may,need,keep] =>
    may+keep==1 && may≤motion && (need==0 || mode==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0],[0,1,1]],[[0,0,1]],[[1,0,0]],[[1,1,0],[0,1,1]],[[1,0,0]],[[0,0,1]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P093

namespace P094
/- 3.5/3 · 134:29 · Obligations.Audit.BookForfeit.offset_loss
Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Убыток и неустойка за один эпизод просрочки
Сарбаш, с. 135. При зачётной неустойке засчитывается присуждённая сумма. Связь с гл. 5.
Денежный долг 1000, три дня по 1 проценту. Предприниматель, договорная санкция, все условия, кроме заявленного отдельно ходатайства, соблюдены. При допуске для демонстрации выбрано уменьшение до половины. Наличие убытка и размер установлены независимо.
Поля фактов · loss:доказанные убытки;motion:ходатайство;paid:уплачено по санкции;full:оговорены убытки сверх санкции
Поля ведомости · sanction:присуждено;extra:дополнительные убытки;total:всего;rest:к исполнению
При убытке 40 снижение переносит 15 между частями присуждения с неизменными 40. При убытке 10 меняется общая сумма. Внесённое сверх санкции уменьшает общий остаток только при зачётном правиле. При штрафной оговорке присуждение 15 и убыток 40 складываются.
Половина — заданная судебная гипотеза, универсального размера снижения нет. Возврат переплаты не рассматривается. -/
def docketKey : String := "Нарушение 4 по долгу 7 должника 10 перед 20. Доказанность обстоятельств для снижения оценивается судом, модель проверяет их последствия. Добровольной уплаты нет · Убыток и неустойка за один эпизод просрочки"

def inputs : List Input :=
  [hearing docketKey [40,1,0,0] 20 20 0,
   hearing docketKey [40,0,0,0] 20 20 0,
   hearing docketKey [10,1,0,0] 20 20 0,
   hearing docketKey [10,0,0,0] 20 20 0,
   hearing docketKey [15,1,0,0] 20 20 0,
   hearing docketKey [40,1,20,0] 20 20 0,
   hearing docketKey [40,1,45,0] 20 20 0,
   hearing docketKey [0,1,0,0] 20 20 0,
   hearing docketKey [40,1,0,1] 20 20 0,
   hearing docketKey [10,1,0,1] 20 20 0,
   hearing docketKey [40,0,0,1] 20 20 0,
   hearing docketKey [40,1,20,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let loss := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let full := ev.history.2.getD 3 0
  let f := ordinary ⟨true,on motion,true,true,true⟩
  let n := rate.scaledAt 3000 / 10000
  let a := if f.review .contract == .mayReduce then some (n/2) else none
  match decideAmount ⟨.contract,n⟩ none f a with
  | .error _ => []
  | .ok d =>
    let kind : DamagesRule := if on full then .cumulative else .offset
    let z := d.compensation kind loss
    let r := kind.remaining z.penalty paid z.damages 0 + kind.remaining z.damages 0 z.penalty paid
    one [z.penalty,z.damages,z.penalty+z.damages,r]

def separate (ev : Input) : Outcomes :=
  let loss := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let full := ev.history.2.getD 3 0
  let fee := 30-15*motion
  let due := max fee loss
  if full==1 then one [fee,loss,fee+loss,fee-paid+loss] else one [fee,due-fee,due,due-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let loss := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 2 0
  let full := ev.history.2.getD 3 0
  match sheet with
  | [sanction,extra,total,rest] =>
    sanction+extra==total && total == (if on full then sanction+loss else max sanction loss) && rest+min (if on full then sanction else total) paid==total
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[15,25,40,40]],[[30,10,40,40]],[[15,0,15,15]],[[30,0,30,30]],[[15,0,15,15]],[[15,25,40,20]],[[15,25,40,0]],[[15,0,15,15]],[[15,40,55,55]],[[15,10,25,25]],[[30,40,70,70]],[[15,40,55,40]]] := by
  rw [trial.replay checked]
  rfl
end P094

end Obligations.Audit.Trial272.Reduction
