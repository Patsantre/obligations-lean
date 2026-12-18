import Audit.Trial272.Kernel
import Audit.BookPointLossPrice
import Audit.BookSpreadTests
import Audit.CoverPriceConsistency

namespace Obligations.Audit.Trial272.Replace
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages Damages.Cover CoverDamageExamples
def build := ContractTransferExamples.construction
def prices (n x y : Nat) : Prices String String :=
  let v := atDay 25
  let d : Deal String String := ⟨endWork.ref,"Д",endWork.ref.creditor,"бригада",v,v,.decided true v,.decided true v,"секция","рубль",n,x⟩
  {completeThrough := atDay 30,deals := if n>0 then [d] else [],spots := [⟨"секция","Тула","рубль",endWork.effective,atDay 25,y⟩]}
def origin (heads : List (Head String)) : File String String :=
  {ref := endWork.ref,market := {place := "Тула",currency := "рубль"},completeThrough := atDay 30,heads}

namespace P210
/- 5.2/1 · 261:17 · Obligations.Audit.CoverPriceConsistency.difference_result
По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Замещение четырёх оставшихся секций
Сарбаш о конкретных и текущих ценах. Смешанный метод из имеющейся модели.
Цена по договору 1000 за секцию. Остаток и нарушение вычисляются из истории работ. У нового исполнителя цена за единицу, рынок в Туле покрывает только незаменённую часть при соответствующем методе.
Поля фактов · qty:количество в сделке;cash:цена сделки;spot:рыночная цена;fillN:учесть рынок;cut:срез
Поля ведомости · workN:осталось работ по старому договору;due:убытки;wrongdoer:обязан новый подрядчик
До прекращения сохраняются четыре секции. При замещении двух из них разница 600 плюс 800, при полной замене рыночная часть исчезает.
Меняется дата среза при общей дате знания. На 24 имеется позднее доказательство текущей цены, но сама сделка ещё не заключена. -/
def docketKey : String := "По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Замещение четырёх оставшихся секций"

def inputs : List Input :=
  [hearing docketKey [2,1300,1400,1] 26 30 0,
   hearing docketKey [2,1300,1400,1] 23 30 0,
   hearing docketKey [2,1300,1400,0] 26 30 0,
   hearing docketKey [4,1300,1400,1] 26 30 0,
   hearing docketKey [0,1300,1400,1] 26 30 0,
   hearing docketKey [2,600,1400,1] 26 30 0,
   hearing docketKey [2,1300,1300,1] 26 30 0,
   hearing docketKey [2,1300,1400,1] 24 30 0]

def actual (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let cash := ev.history.2.getD 1 0
  let spot := ev.history.2.getD 2 0
  let fillN := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let r := endWork.ref
  match workClaim build (origin []) endWork ⟨r.contract,r.duty,"цена",10,1000,0⟩ "разница" id (prices qty cash spot) (.deals (on fillN)) ⟨cut,18⟩ ev.knownThrough (fun _ => .liable) (fun _ n => n) with
  | .ok (w,z) => one [w,z.damages,bit (z.damagesDuty.any fun d => d.debtor==r.debtor && d.creditor==r.creditor)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let qty := ev.history.2.getD 0 0
  let cash := ev.history.2.getD 1 0
  let spot := ev.history.2.getD 2 0
  let fillN := ev.history.2.getD 3 0
  let cut := ev.cut.day
  if cut<24 then one [4,0,0] else
  let n := if cut<25 then 0 else qty
  let m := (4-n)*fillN
  let x := n*cash+m*spot-(n+m)*1000
  one [0,x,bit (x>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [workN,due,wrongdoer] =>
    workN==4*bit (cut<24) && (due>0)==(wrongdoer==1) && (workN==0 || due==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1400,1]],[[4,0,0]],[[0,600,1]],[[0,1200,1]],[[0,1600,1]],[[0,0,0]],[[0,1200,1]],[[0,1600,1]]] := by
  rw [trial.replay checked]
  rfl
end P210

namespace P211
/- 5.2/2 · 262:6 · Obligations.Audit.BookSpread.exact
По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Можно ли объяснить две выписки одной ценой
Реконструкция проверки записей о разнице по Сарбашу. Общий рынок одной даты и одного товара.
Две партии по две единицы каждая с базой 100. Для покупки одна замена по 130, для продажи по 100. Вход задаёт котировки источников, суммы потерь вычисляются.
Поля фактов · askN:котировка при покупке;bidN:котировка при продаже;contractN:цена конкретной покупки
Поля ведомости · firstN:потеря покупателя;secondN:потеря продавца;ok:есть единая цена;least:наименьшая, если есть
Котировки 90 и 89 при положительных потерях 20 и 11 несовместимы. При нулевой потере допустим интервал, расхождение котировок может не менять совместимость.
Разные стороны экономически самостоятельных сделок не считаются одним кредитором. Конфликт относится только к условию общей цены. -/
def docketKey : String := "По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Можно ли объяснить две выписки одной ценой"

def inputs : List Input :=
  [hearing docketKey [90,90,130] 26 26 0,
   hearing docketKey [90,89,130] 26 26 0,
   hearing docketKey [91,90,130] 26 26 0,
   hearing docketKey [90,90,110] 26 26 0,
   hearing docketKey [89,90,110] 26 26 0,
   hearing docketKey [90,100,130] 26 26 0,
   hearing docketKey [100,100,130] 26 26 0,
   hearing docketKey [100,110,130] 26 26 0]

def actual (ev : Input) : Outcomes :=
  let askN := ev.history.2.getD 0 0
  let bidN := ev.history.2.getD 1 0
  let contractN := ev.history.2.getD 2 0
  match BookSpread.spread .buy 100 contractN askN,BookSpread.spread .sell 100 100 bidN with
  | .ok a,.ok b =>
    let rows : List BookSpread.Row := [⟨.buy,100,contractN,a⟩,⟨.sell,100,100,b⟩]
    let ok := BookSpread.check rows
    one [a,b,bit ok,if ok then BookSpread.lower rows else 0]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let askN := ev.history.2.getD 0 0
  let bidN := ev.history.2.getD 1 0
  let contractN := ev.history.2.getD 2 0
  let a := contractN+askN-200
  let b := 100-bidN
  let s := if a>0 then askN else if b>0 then bidN else 100
  let fits := contractN+s-200==a && 100-s==b
  one [a,b,bit fits,if fits then s else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let contractN := ev.history.2.getD 2 0
  match sheet with
  | [firstN,secondN,ok,least] =>
    if ok==1 then firstN+200≥contractN+least && firstN==contractN+least-200 && secondN==100-least else least==0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[20,10,1,90]],[[20,11,0,0]],[[21,10,0,0]],[[0,10,1,90]],[[0,10,1,90]],[[20,0,0,0]],[[30,0,1,100]],[[30,0,1,100]]] := by
  rw [trial.replay checked]
  rfl

open BookSpread in
theorem incompatible : ¬ ∃ s, ∀ x ∈ ([⟨.buy,100,130,20⟩,⟨.sell,100,100,11⟩] : List Row), matchesRow x s := by
  rw [← BookSpread.exact]
  decide
end P211

namespace P212
/- 5.2/3 · 263:11 · Obligations.Audit.BookPointLoss.repeated
По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Однократность учёта статьи разницы
Сарбаш о возмещении, программная защита от повторного включения одной потери.
В деле уже есть заявленная статья 600. Для двух секций куплена замена. При номере 1 это та же разница, при номере 2 отдельный подтверждённый расход.
Поля фактов · codeN:номер статьи;unitN:цена замены;existsN:есть ранее включённая статья
Поля ведомости · rejected:конфликт идентификатора;due:сумма;hasClaim:присуждение
Одинаковая сумма по двум статьям допустима, одинаковое обозначение одной статьи блокирует повтор и при нулевой новой разнице.
Конфликт адресации требует проверки журнала. Разные названия одного и того же экономического ущерба здесь не распознаются. -/
def docketKey : String := "По подряду 4.16/§ у нового подрядчика просрочены четыре из десяти секций с 21. Остаток прекращён 24 из-за этого нарушения. На 25 есть сделка и котировка на момент прекращения. Средний опыт отдельно проверяет согласованность рыночных выписок. · Однократность учёта статьи разницы"

def inputs : List Input :=
  [hearing docketKey [2,1300,1] 26 30 0,
   hearing docketKey [1,1300,1] 26 30 0,
   hearing docketKey [1,1300,0] 26 30 0,
   hearing docketKey [2,1000,1] 26 30 0,
   hearing docketKey [1,1000,1] 26 30 0,
   hearing docketKey [1,1000,0] 26 30 0,
   hearing docketKey [2,1400,1] 26 30 0]

def actual (ev : Input) : Outcomes :=
  let codeN := ev.history.2.getD 0 0
  let unitN := ev.history.2.getD 1 0
  let existsN := ev.history.2.getD 2 0
  let head : Head String := ⟨if codeN==1 then "разница" else "склад",atDay 25,.decided true (atDay 25),.actual (.established 600 (atDay 25))⟩
  let f := origin (if on existsN then [head] else [])
  match Cover.award f ⟨f.ref,.liable⟩ "разница" endWork ⟨"секция","Тула","рубль",4,1000,.buy⟩ (prices 2 unitN 1400) (.deals false) ev.cut ev.knownThrough (fun _ n => n) with
  | .ok z => one [0,z.damages,bit z.damagesDuty.isSome]
  | .error .scope => one [1,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let codeN := ev.history.2.getD 0 0
  let unitN := ev.history.2.getD 1 0
  let existsN := ev.history.2.getD 2 0
  if existsN==1 && codeN==1 then one [1,0,0] else
  let n := 600*existsN+2*(unitN-1000)
  one [0,n,bit (n>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let existsN := ev.history.2.getD 2 0
  match sheet with
  | [rejected,due,hasClaim] =>
    (due>0)==(hasClaim==1) && rejected+hasClaim≤1 && (rejected==0 || existsN==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1200,1]],[[1,0,0]],[[0,600,1]],[[0,600,1]],[[1,0,0]],[[0,0,0]],[[0,1400,1]]] := by
  rw [trial.replay checked]
  rfl
end P212

end Obligations.Audit.Trial272.Replace
