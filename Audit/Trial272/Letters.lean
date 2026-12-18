import Audit.Trial272.Kernel
import Audit.BookBoundaryCommon
import Audit.BookBoundaryTests
import Audit.BookCessionPapersAdvice
import Audit.BookCessionPapersTests
import Audit.BookLettersTrace

namespace Obligations.Audit.Trial272.Letters
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer

namespace P172
/- 4.4/2 · 220:34 · Obligations.Audit.BookLetters.boundary
Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Когда можно платить прежнему адресату
Сарбаш, последнее сообщённое звено цепочки и требование доказательств. Момент окончания разумного ожидания задан извне.
Письмо от арендодателя в день 8. Второе либо отсутствует, либо пришло в 9 от фонда или C. При необходимости подтверждение предоставлено в 10. Граница ожидания 11.
Поля фактов · arrived:есть второе письмо;old:от фонда;proved:представлено подтверждение;cut:день
Поля ведомости · payee:2 фонд 3 C;missing:не доказано звеньев;also:можно также фонду;stage:номер последнего звена
Неподтверждённое письмо C меняет адресата, сохраняя право ждать документов. С границы 11 доступен и фонд. Молчаливое второе звено указания не меняет.
Обоснованность срока ожидания не выведена из календаря. Возможность исполнения не означает произведённый платёж. -/
def docketKey : String := "Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Когда можно платить прежнему адресату"

def inputs : List Input :=
  [hearing docketKey [1,0,0] 11 12 0,
   hearing docketKey [0,0,0] 11 12 0,
   hearing docketKey [1,1,0] 11 12 0,
   hearing docketKey [1,0,1] 11 12 0,
   hearing docketKey [1,0,0] 10 12 0,
   hearing docketKey [1,0,0] 8 12 0,
   hearing docketKey [1,0,1] 9 12 0]

def actual (ev : Input) : Outcomes :=
  let arrived := ev.history.2.getD 0 0
  let old := ev.history.2.getD 1 0
  let proved := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let raw := BookLetters.chain true (on old)
  let n := {BookLetters.msg BookLetters.second 9 (on old) with confirmed := if on proved then some ⟨10,0⟩ else none,mayPayOldAgain := if on old then none else some ⟨11,0⟩}
  let xs := [BookLetters.msg BookLetters.first 8 true] ++ (if on arrived then [n] else [])
  let c := {raw with base := {raw.base with notices := xs}}
  match c.adviceAt ⟨cut,0⟩ with
  | .ok a =>
    let v := if a.notifiedPayee=="C" then 3 else if a.notifiedPayee=="фонд" then 2 else 9
    let k := if a.lastDeal==some "B" then 2 else if a.lastDeal==some "У" then 1 else 9
    one [v,a.missing.length,bit (a.mayAlsoPay==some "фонд"),k]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let arrived := ev.history.2.getD 0 0
  let old := ev.history.2.getD 1 0
  let proved := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let second := arrived*bit (cut≥9)
  let need := second*(1-old)*bit (proved==0 || cut<10)
  one [2+second,need,need*bit (cut≥11),1+second]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [payee,missing,also,stage] =>
    payee==stage+1 && also≤missing && missing≤stage-1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,1,1,2]],[[2,0,0,1]],[[3,0,0,2]],[[3,0,0,2]],[[3,1,0,2]],[[2,0,0,1]],[[3,1,0,2]]] := by
  rw [trial.replay checked]
  rfl
end P172

namespace P173
/- 4.4/3 · 221:13 · Obligations.Audit.BookCessionPapers.combined
Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Арендодатель должен передать фонду оригинал D и информацию I
Сарбаш об обязанностях цедента приобретателю. Дедупликация перечня и сопоставление формы, содержания, адресата — реконструкция.
Суммы до и после переходов из одного журнала. I получено в 9. Основная передача D в 10. Дефект 1 чужое звено, 2 передано C, 3 копия, 4 неполнота, 5 нет получения. Дополнительный подлинник в 12.
Поля фактов · defect:дефект D;replaceDoc:дослан оригинал;early:до уступки;late:после уступок;cut:день
Поля ведомости · assigned:объём звена У;left:к C осталось;payee:адресат C;count:осталось обязанностей;materials:1 документ 2 сведения 3 оба
Неверное звено, адресат и копия оставляют D за цедентом даже после полной оплаты основного долга. Исправление в 12 снимает обязанность. Поздняя оплата не меняет объём передачи на дату уступки.
Заданный перечень документов принимается достаточным. Нуждаемость в других материалах и её доказывание за рамками. -/
def docketKey : String := "Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Арендодатель должен передать фонду оригинал D и информацию I"

def inputs : List Input :=
  [hearing docketKey [1,0,2000,8000] 11 12 0,
   hearing docketKey [0,0,2000,8000] 11 12 0,
   hearing docketKey [2,0,2000,8000] 11 12 0,
   hearing docketKey [3,0,2000,8000] 11 12 0,
   hearing docketKey [4,0,2000,8000] 11 12 0,
   hearing docketKey [5,0,2000,8000] 11 12 0,
   hearing docketKey [1,1,2000,8000] 11 12 0,
   hearing docketKey [1,1,2000,8000] 12 12 0,
   hearing docketKey [1,0,2000,0] 11 12 0,
   hearing docketKey [1,0,0,0] 11 12 0,
   hearing docketKey [1,0,2000,8000] 8 12 0,
   hearing docketKey [1,0,2000,8000] 12 12 0]

def actual (ev : Input) : Outcomes :=
  let defect := ev.history.2.getD 0 0
  let replaceDoc := ev.history.2.getD 1 0
  let early := ev.history.2.getD 2 0
  let late := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let v := BookCessionPapers.file defect
  let extra := ((BookCessionPapers.file 0).handed.take 1).map fun h => {h with received := some ⟨12,0⟩}
  let w := {v with handed := v.handed ++ (if on replaceDoc then extra else [])}
  let c := BookCessionPapers.revise (BookLetters.chain true true) [⟨v.right,"p",⟨5,10⟩,.pay ⟨"арендатор","арендодатель",.money "RUB",early,false⟩⟩,⟨v.right,"q",⟨11,0⟩,.pay ⟨"арендатор","C",.money "RUB",late,false⟩⟩]
  let t : Surety.Moment := ⟨cut,0⟩
  match c.stageFor v.deal t, c.adviceAt t, w.outstanding c t, c.atTime t with
  | .ok (some s), .ok a, .ok os, .ok z =>
    let ok := os.all fun o => match o.content with | .perform act => act.quantity==s.quantity | _ => false
    if ok then one [s.quantity,z.account.holderBalance,bit (a.notifiedPayee=="C"),os.length,(os.map BookCessionPapers.code).foldl (· + ·) 0] else []
  | _,_,_,_ => []

def separate (ev : Input) : Outcomes :=
  let defect := ev.history.2.getD 0 0
  let replaceDoc := ev.history.2.getD 1 0
  let early := ev.history.2.getD 2 0
  let late := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let d := bit ((defect>0 || cut<10) && (replaceDoc==0 || cut<12))
  let i := bit (cut<9)
  one [10000-early,10000-early-bit (cut≥11)*late,1,d+i,d+2*i]

def balance (ev : Input) (sheet : Record) : Bool :=
  let early := ev.history.2.getD 2 0
  match sheet with
  | [assigned,left,_,count,materials] =>
    assigned+early==10000 && left≤assigned && count≤2 && materials≤3
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[8000,0,1,1,1]],[[8000,0,1,0,0]],[[8000,0,1,1,1]],[[8000,0,1,1,1]],[[8000,0,1,1,1]],[[8000,0,1,1,1]],[[8000,0,1,1,1]],[[8000,0,1,0,0]],[[8000,8000,1,1,1]],[[10000,10000,1,1,1]],[[8000,8000,1,2,3]],[[8000,0,1,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P173

namespace P174
/- 4.5/§ · 221:39 · Obligations.Audit.BookBoundary.check_iff
Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Два возражения и один момент первого уведомления
Сарбаш, граница включительна для возражений. Ветка sinceJune2018 отдельно требует дополнительных сведений. Реконструкция проверяет единство времени.
Основание A в момент 0 дня 8, B в следующий момент. Должник узнаёт об обоих в день 11. Второе звено сообщено в указанный день и момент, первое в день 10. Срез дня 12.
Поля фактов · dayN:день сообщения B;slot:момент;mode:0 книга 1 поздняя редакция
Поля ведомости · a:возражение A 1 сохранено 2 открыто;b:возражение B;split:совместимы наблюдения A да B нет;date:первый день
Одно основание проходит и другое нет лишь при первой доставке в 8.0. Поздняя редакция оставляет разумный срок открытым. Отдельная проверка относится только ко времени.
Пара наблюдений не используется для допуска истории. Доказан отдельный конфликт при выборе доставок из 5 и 8 с известным 9 для оснований 6 и 7. -/
def docketKey : String := "Ущерб 10000 после расчётов по обеспечению. Арендодатель уступил требование к арендатору фонду в 6.9, затем фонд уступил C в 7.0. Номера звеньев «У» и «B» · Два возражения и один момент первого уведомления"

def inputs : List Input :=
  [hearing docketKey [8,0] 12 12 0,
   hearing docketKey [8,1] 12 12 0,
   hearing docketKey [7,0] 12 12 0,
   hearing docketKey [9,0] 12 12 0,
   hearing docketKey [8,0] 12 12 1,
   hearing docketKey [8,1] 12 12 1,
   hearing docketKey [11,0] 12 12 0]

def actual (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let mode := ev.reading
  let raw := BookLetters.chain true true
  let n := {BookLetters.msg BookLetters.second dayN true with delivery := .received ⟨dayN,slot⟩}
  let c := {raw with base := {raw.base with notices := [BookLetters.msg BookLetters.first 10 true,n],terms := {edition := if mode==0 then .book2016 else .sinceJune2018}}}
  let test := fun (id : String) (moment : Nat) =>
    let g : Defences.Ground String String := ⟨id,c.base.claim.id,c.base.claim.debtor,.original,c.base.claim.creditor,⟨8,moment⟩,some ⟨11,0⟩,true⟩
    match Defences.assess c g "C" ⟨12,0⟩ with
    | .ok .preserved => 1
    | .ok .laterGround => 0
    | .error .reasonableTime => 2
    | _ => 9
  match Defences.originalNoticeLists c ⟨12,0⟩ with
  | .ok (ds,_) => one [test "A" 0,test "B" 1,bit (BookBoundary.check [⟨8,0⟩] [⟨8,1⟩] ds),((Defences.firstNotice ds).map Surety.Moment.day).getD 99]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let dayN := ev.history.2.getD 0 0
  let slot := ev.history.2.getD 1 0
  let mode := ev.reading
  let k := mode+1
  one [k*bit (dayN≥8),k*bit (dayN>8 || (dayN==8 && slot>0)),bit (dayN==8 && slot==0),min 10 dayN]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [a,b,split,date] =>
    b≤a && (split==0 || (a>0 && b==0)) && date≤10
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,1,8]],[[1,1,0,8]],[[0,0,0,7]],[[1,1,0,9]],[[2,0,1,8]],[[2,2,0,8]],[[1,1,0,10]]] := by
  rw [trial.replay checked]
  rfl

theorem noSingleDate :
    ¬ ∃ chosen, (∀ t ∈ chosen, t ∈ [Surety.Moment.mk 5 0,⟨8,0⟩]) ∧
       BookBoundary.explains [⟨6,0⟩] [⟨7,0⟩] ([⟨9,0⟩] ++ chosen) := by
  rw [← BookBoundary.exact]
  decide
end P174

end Obligations.Audit.Trial272.Letters
