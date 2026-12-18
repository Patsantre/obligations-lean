import Audit.Trial272.Kernel
import Audit.BookAssetTests
import Audit.BookReserveBalance
import Audit.BookReserveTests
import Audit.BookSecurityGapsCore

namespace Obligations.Audit.Trial272.Reserve
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open SecurityPayment
def rent (asset : Asset Nat) (party condition release : Nat) :=
  let f := BookReserve.file (.money 1) asset .loss release
  {f with journal := [⟨1,1,⟨1,0⟩,.receipt ⟨2,3,.money 1,10,.fund⟩⟩,⟨1,2,⟨2,0⟩,.arises ⟨4,party,3,asset,8,.loss⟩⟩,⟨1,3,⟨3,0⟩,.fact condition⟩,⟨1,4,⟨4,0⟩,.endCoverage⟩]}

namespace P158
/- 3.27/1 · 203:40 · Obligations.Audit.BookReserve.linked
Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Доступность средств по определённому долгу арендатора
Сарбаш о распространении на будущий долг. Правило расхода применяется после наступления согласованного факта.
Основание — ущерб. Взнос в валюте 1. Меняется валюта долга, должник, номер события или срез. Прямых погашений нет.
Поля фактов · currency:валюта долга;party:должник;event:условие;cut:день
Поля ведомости · held:удерживается;used:зачтено;debt:долг 4;refund:возврат
Для будущего долга в валюте 1 списывается 8 при факте 5, и оставшиеся 2 сразу освобождаются при погашении последнего долга. Подмена валюты, вносителя или условия оставляет долг 8 и исключает расход.
Встречный долг третьего лица не присоединяется к обеспечению. Доказанность размера ущерба здесь задана. -/
def docketKey : String := "Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Доступность средств по определённому долгу арендатора"

def inputs : List Input :=
  [hearing docketKey [1,2,5] 3 4 0,
   hearing docketKey [1,2,5] 2 4 0,
   hearing docketKey [2,2,5] 3 4 0,
   hearing docketKey [1,7,5] 3 4 0,
   hearing docketKey [1,2,8] 3 4 0,
   hearing docketKey [1,2,5] 4 4 0,
   hearing docketKey [2,2,5] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let currency := ev.history.2.getD 0 0
  let party := ev.history.2.getD 1 0
  let event := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let f := rent (.money currency) party event 0
  match BookReserve.report f cut with
  | .inr (a,b,c,some x) => one [a,c,x,b]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let currency := ev.history.2.getD 0 0
  let party := ev.history.2.getD 1 0
  let event := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let draw := 8*bit (event==5 && cut≥3 && currency==1 && party==2)
  let back := bit (cut≥4 || draw==8)*(10-draw)
  one [10-draw-back,draw,8-draw,back]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [held,used,debt,refund] =>
    used+debt==8 && held+used+refund==10
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,8,0,2]],[[10,0,8,0]],[[10,0,8,0]],[[10,0,8,0]],[[10,0,8,0]],[[0,8,0,2]],[[0,0,8,10]]] := by
  rw [trial.replay checked]
  rfl
end P158

namespace P159
/- 3.27/2 · 205:16 · Obligations.Audit.BookReserve.close
Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Окончание обеспечения с использованным и целым остатком
Сарбаш, по умолчанию остаток подлежит возврату, если согласованное основание не наступило либо обеспечение прекратилось.
Сумма долга 8. Специального распоряжения об остатке нет. В отдельной записи на день 5 отражается реально возвращённая сумма.
Поля фактов · event:номер события;cut:день;repaid:фактически возвращено
Поля ведомости · held:удерживается;due:держатель должен;back:возвращено;used:зачтено;closed:закрыто
После погашения единственного долга уже в день 3 причитается 2. Без этого события в день 4 возврат равен 10. Уплата 2 в день 5 уменьшает возникший долг, но не меняет уже зачтённую сумму.
Срок покрытия задан отдельно от окончания аренды. Вывод не определяет проценты за задержку возврата. -/
def docketKey : String := "Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Окончание обеспечения с использованным и целым остатком"

def inputs : List Input :=
  [hearing docketKey [5,0] 4 5 0,
   hearing docketKey [5,0] 3 5 0,
   hearing docketKey [6,0] 4 5 0,
   hearing docketKey [6,0] 3 5 0,
   hearing docketKey [5,0] 5 5 0,
   hearing docketKey [5,2] 5 5 0,
   hearing docketKey [6,2] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let event := ev.history.2.getD 0 0
  let repaid := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let f := rent (.money 1) 2 event 0
  let xs := f.journal ++ (if repaid>0 then [⟨1,5,⟨5,0⟩,.receipt ⟨3,2,.money 1,repaid,.giveBack⟩⟩] else [])
  match ({f with journal := xs} : SecurityPayment.File Nat Nat).atTime ⟨cut,0⟩ with
  | .ok s => one [s.fund.held,s.fund.toReturn,s.fund.returned,s.fund.used,bit s.closed]
  | .error _ => []

def separate (ev : Input) : Outcomes :=
  let event := ev.history.2.getD 0 0
  let repaid := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let n := 8*bit (event==5)
  let x := bit (cut≥4 || n==8)
  one [(10-n)*(1-x),x*(10-n)-repaid,repaid,n,x]

def balance (ev : Input) (sheet : Record) : Bool :=
  let repaid := ev.history.2.getD 1 0
  match sheet with
  | [held,due,back,used,closed] =>
    held+due+back+used==10 && held*closed==0 && back==repaid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,2,0,8,1]],[[0,2,0,8,1]],[[0,10,0,0,1]],[[10,0,0,0,0]],[[0,2,0,8,1]],[[0,0,2,8,1]],[[0,8,2,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P159

namespace P160
/- 3.27/3 · 205:40 · Obligations.Audit.BookReserve.priority
Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Один факт вызывает уменьшение фонда и погашение
Реконструкция. Программа сначала освобождает средства, второй порядок является самостоятельным вариантом. Сарбаш не задаёт здесь однозначного приоритета.
Одинаковый срез по долгу 4. Предельное списание 8. При событии 5 в день 3 возникает также основание для частичного возврата. Два расчёта начинаются с одного состояния дня 2.
Поля фактов · release:освободить;draw:предел списания
Поля ведомости · firstBack:возврат первым;thenUse:после зачтено;firstUse:списание первым;thenBack:после вернуть;same:совпало;held:остаток до закрытия;finalBack:к возврату после автоматического закрытия в первом порядке
При освобождении 6 и долге 8 результат 6 и 4 либо 2 и 8. При общей потребности ровно 10 порядок безразличен. Нулевое списание также снимает конкуренцию.
С журналом автоматического списания сверено при лимите 8 с учётом закрытия при полном погашении долга. Меньшие пределы рассматриваются как два распоряжения по тому же счёту. Порядки не суммируются. -/
def docketKey : String := "Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Один факт вызывает уменьшение фонда и погашение"

def inputs : List Input :=
  [hearing docketKey [6,8] 3 3 0,
   hearing docketKey [2,8] 3 3 0,
   hearing docketKey [0,8] 3 3 0,
   hearing docketKey [6,4] 3 3 0,
   hearing docketKey [6,5] 3 3 0,
   hearing docketKey [6,0] 3 3 0,
   hearing docketKey [12,8] 3 3 0]

def actual (ev : Input) : Outcomes :=
  let release := ev.history.2.getD 0 0
  let draw := ev.history.2.getD 1 0
  let f := rent (.money 1) 2 5 release
  match f.atTime ⟨2,0⟩ with
  | .ok s =>
    let ready := {s with fund := s.fund.release release}
    let a := (ready.applyCredit f.terms 4 draw).fund
    let b := (s.applyCredit f.terms 4 draw).fund.release release
    let final := if a.used==8 then a.release a.held else a
    let matchesLog := match f.atTime ⟨3,0⟩ with | .ok x => draw<8 || x.fund==final | _ => false
    if matchesLog && a.held==b.held then one [a.toReturn,a.used,b.used,b.toReturn,bit (a==b),a.held,final.toReturn] else []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let release := ev.history.2.getD 0 0
  let draw := ev.history.2.getD 1 0
  let back := min release 10
  let amount := min draw 8
  one [back,min amount (10-back),amount,min release (10-amount),bit (draw==0 || release+amount≤10),10-release-amount,if amount==8 && back≤2 then 2 else back]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [firstBack,thenUse,firstUse,thenBack,same,held,finalBack] =>
    finalBack≥firstBack && firstBack+thenUse+held==10 && firstUse+thenBack+held==10 && same==bit (thenUse==firstUse)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,7,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[6,4,8,2,0,0,6]],[[2,8,8,2,1,0,2]],[[0,8,8,0,1,2,2]],[[6,4,4,6,1,0,6]],[[6,4,5,5,0,0,6]],[[6,0,0,6,1,4,6]],[[10,0,8,2,0,0,10]]] := by
  rw [trial.replay checked]
  rfl
end P160

namespace P161
/- 3.27/4 · 206:24 · Obligations.Audit.BookSecurityGaps.noInterest
Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Согласованы ли проценты на денежный фонд
Сарбаш, в основном прочтении проценты за пользование без соглашения не начисляются. Арифметика через общую модель процентов.
Здесь фонд 3650 внесён в день 1 и не уменьшался. При наличии условия начисление на начало дня со следующего дня. Обычный год, ставка 1000 базисных пунктов. Уплата процентов от держателя в день 2 независима от условия.
Поля фактов · clause:есть условие;paidN:уплачено;cut:день
Поля ведомости · accrued:начислено;paid:принято;due:причитается;over:излишек
Без соглашения начислено ноль, даже при выплате 1. При оговорке суточная величина 1, за два дня 2, после платежа 1 остаётся 1.
Дальнейшее основание взыскания излишка не выводится. Иное общее прочтение об автоматическом начислении не принято. -/
def docketKey : String := "Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Согласованы ли проценты на денежный фонд"

def inputs : List Input :=
  [hearing docketKey [0,0] 3 3 0,
   hearing docketKey [1,0] 3 3 0,
   hearing docketKey [0,1] 3 3 0,
   hearing docketKey [1,1] 3 3 0,
   hearing docketKey [1,0] 1 3 0,
   hearing docketKey [1,0] 2 3 0,
   hearing docketKey [0,0] 2 3 0]

def actual (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let paidN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let raw := rent (.money 1) 2 5 0
  let c : InterestClause := {fromExclusive := 1}
  let t := {raw.terms with initial := 3650,interest := if on clause then some c else none}
  let xs : List (Entry Nat Nat) := [⟨1,1,⟨1,0⟩,.receipt ⟨2,3,.money 1,3650,.fund⟩⟩]
  let f : SecurityPayment.File Nat Nat := ⟨t,xs ++ (if paidN>0 then [⟨1,2,⟨2,0⟩,.receipt ⟨3,2,.money 1,paidN,.interest⟩⟩] else [])⟩
  match f.interestThrough cut (fun _ => ⟨.common,none,some 1000,some 1000⟩) with
  | .ok z => one [z.accrued,z.received,z.outstanding,z.excess]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let paidN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let n := (cut-1)*clause
  one [n,paidN,n-paidN,paidN-n]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [accrued,paid,due,over] =>
    accrued+over==paid+due && due*over==0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,0]],[[2,0,2,0]],[[0,1,0,1]],[[2,1,1,0]],[[0,0,0,0]],[[1,0,1,0]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P161

namespace P162
/- 3.28/§ · 207:13 · Obligations.Audit.BookAsset.shares
Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Фонд акций и обязательство передать 8 бумаг
Сарбаш, перенос конструкции на родовые предметы. Совпадение выпуска и вида проверяет программа.
Вид 1 акции, 2 облигации, 3 индивидуальная вещь. Взнос и требование фиксируют один вид с указанными выпусками. Основание 1 передача, 0 денежный убыток. Оценка после закрытия.
Поля фактов · asset:вид;issue:номер предмета фонда;otherIssue:номер предмета долга;delivery:передача
Поля ведомости · valid:вид допустим;used:погашено;returnN:вернуть;debt:осталось
Акциями подходящего выпуска погашаются 8, вернуть 2. Другой выпуск оставляет все 10 к возврату и 8 долга. Для индивидуальной вещи режим неприменим.
Числовой идентификатор не доказывает тождество ценных бумаг по документам. Некорректный вид исключает весь расчёт. -/
def docketKey : String := "Соглашение 1 между вносителем 2 и держателем 3. По умолчанию внесено 10 в день 1. Долг 4 на 8 возник в день 2, согласованное событие 5 ожидается в 3. В день 4 прекращается всё обеспечение · Фонд акций и обязательство передать 8 бумаг"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1] 4 4 0,
   hearing docketKey [1,1,2,1] 4 4 0,
   hearing docketKey [1,2,2,1] 4 4 0,
   hearing docketKey [2,1,1,1] 4 4 0,
   hearing docketKey [3,1,1,1] 4 4 0,
   hearing docketKey [1,1,1,0] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let issue := ev.history.2.getD 1 0
  let otherIssue := ev.history.2.getD 2 0
  let delivery := ev.history.2.getD 3 0
  let kind := fun (i : Nat) => match asset with | 1 => Asset.shares i | 2 => .bonds i | _ => .individual i
  let f := BookReserve.file (kind issue) (kind otherIssue) (if on delivery then .delivery else .loss) 0
  match BookReserve.report f 4 with
  | .inr (0,b,u,some x) => one [1,u,b,x]
  | .inl .asset => one [0,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let asset := ev.history.2.getD 0 0
  let issue := ev.history.2.getD 1 0
  let otherIssue := ev.history.2.getD 2 0
  let delivery := ev.history.2.getD 3 0
  if asset==3 then one [0,0,0,0] else
  let q := 8*delivery*bit (issue==otherIssue)
  one [1,q,10-q,8-q]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [valid,used,returnN,debt] =>
    used+returnN==10*valid && used+debt==8*valid
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,8,2,0]],[[1,0,10,8]],[[1,8,2,0]],[[1,8,2,0]],[[0,0,0,0]],[[1,0,10,8]]] := by
  rw [trial.replay checked]
  rfl
end P162

end Obligations.Audit.Trial272.Reserve
