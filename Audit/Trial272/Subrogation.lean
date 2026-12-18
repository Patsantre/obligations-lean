import Audit.Trial272.Kernel
import Audit.BookSecurityGapsCore
import Audit.BookSubrogationTests

namespace Obligations.Audit.Trial272.Subrogation
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety
def supplyFile (part paidInterest key : Nat) : RecoveryFile String String :=
  {BookSubrogation.mixed with journal := [⟨"поставка",2,.principal,part,some "поручительство"⟩,⟨"поставка",2,.interest,paidInterest,some (if on key then "поручительство" else "другое")⟩]}

namespace P108
/- 3.10/1 · 153:5 · Obligations.Audit.BookSubrogation.interest_in_base
Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Выплата по поставке в день 2, процентная база
Сарбаш, включение уплаченных процентов в базу. Для вычисления отдельно взят поздний вариант interestOnPayment из модели.
Обычный год, 1000 базисных пунктов, без округления и погашений. Признак 1 связывает уплаченные проценты с тем же поручительством. Код 2 требует отдельно согласовать округление.
Поля фактов · charge:уплаченные проценты;key:то же поручительство;cut:день
Поля ведомости · base:база платежа;status:1 точно 2 округление;interest:добавка
Выплата 3650 даёт единицу за день. По базе 3600 возникает остаточная дробь. До дня платежа нет даже базы.
Код округления сохраняет открытый размер, ноль в графе добавки в этом случае служебный. -/
def docketKey : String := "Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Выплата по поставке в день 2, процентная база"

def inputs : List Input :=
  [hearing docketKey [50,1] 3 4 0,
   hearing docketKey [0,1] 3 4 0,
   hearing docketKey [50,0] 3 4 0,
   hearing docketKey [50,1] 2 4 0,
   hearing docketKey [50,1] 1 4 0,
   hearing docketKey [50,1] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let charge := ev.history.2.getD 0 0
  let key := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let f := supplyFile 3600 charge key
  match f.additional cut (.interestOnPayment 2 (fun _ => (.common,some 1000)) .exact 0) with
  | .ok n => one [f.paid cut,1,n]
  | .error .roundingNeeded => one [f.paid cut,2,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let charge := ev.history.2.getD 0 0
  let key := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let x := if cut<2 then 0 else 3600+charge*key
  let num := x*(cut-2)
  if num%3650==0 then one [x,1,num/3650] else one [x,2,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [base,status,interest] =>
    status==2 || interest*3650==base*(cut-2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3650,1,1]],[[3600,2,0]],[[3600,2,0]],[[3650,1,0]],[[0,1,0]],[[3650,1,2]]] := by
  rw [trial.replay checked]
  rfl
end P108

namespace P109
/- 3.10/2 · 155:10 · Obligations.Audit.BookSubrogation.interest_in_base
Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Документы и обеспечение вслед за выплатой
Сарбаш, разные обязанности после перехода. Учитываем лишь права, относящиеся к поставке.
Журнал содержит цену 3600 и проценты 50. Указано, какие документы и права уже переданы. Другое обеспечение либо существует, либо отсутствует.
Поля фактов · docs:удостоверено;rights:передано;secure:есть обеспечение;cut:день
Поля ведомости · acquired:перешло;missingDoc:документы К→П;missingSecurity:права К→П
После передачи документов на 3600 остаются документы на 50 и обеспечение на 3650. Одно действие не погашает другое.
Оценка обеспечения и его действительность вне проверки. Точное совпадение К, П и номера проверяется в самом результате. -/
def docketKey : String := "Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Документы и обеспечение вслед за выплатой"

def inputs : List Input :=
  [hearing docketKey [3600,0,1] 3 3 0,
   hearing docketKey [3600,0,0] 3 3 0,
   hearing docketKey [3650,0,1] 3 3 0,
   hearing docketKey [3600,3600,1] 3 3 0,
   hearing docketKey [3650,3650,1] 3 3 0,
   hearing docketKey [0,0,1] 3 3 0,
   hearing docketKey [0,0,1] 1 3 0]

def actual (ev : Input) : Outcomes :=
  let docs := ev.history.2.getD 0 0
  let rights := ev.history.2.getD 1 0
  let secure := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let f := supplyFile 3600 50 1
  match f.handover cut docs rights (on secure) with
  | .error _ => []
  | .ok (a,b) =>
    let x := match a with
      | some ⟨"К","П",.perform (.provideDocuments "поставка" n)⟩ => n
      | none => 0
      | _ => 9999
    let y := match b with
      | some ⟨"К","П",.perform (.handOverSecurityRights "поставка" n)⟩ => n
      | none => 0
      | _ => 9999
    one [f.paid cut,x,y]

def separate (ev : Input) : Outcomes :=
  let docs := ev.history.2.getD 0 0
  let rights := ev.history.2.getD 1 0
  let secure := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let n := bit (cut≥2)*3650
  one [n,n-docs,(n-rights)*secure]

def balance (ev : Input) (sheet : Record) : Bool :=
  let docs := ev.history.2.getD 0 0
  let rights := ev.history.2.getD 1 0
  let secure := ev.history.2.getD 2 0
  match sheet with
  | [acquired,missingDoc,missingSecurity] =>
    docs+missingDoc==acquired && (rights+missingSecurity==acquired*secure)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3650,50,3650]],[[3650,50,0]],[[3650,0,3650]],[[3650,50,50]],[[3650,0,0]],[[3650,3650,3650]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P109

namespace P110
/- 3.10/3 · 155:33 · Obligations.Audit.BookSecurityGaps.special
Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Внутреннее соглашение Д с П по той же выплате
Сарбаш. Особое условие внутреннего отношения и общий порядок рассмотрены отдельно.
П платит цену 3600 в день 2. При специальном условии подлежит уплате согласованная фиксированная часть. По общему порядку добавка 5 и отдельно не покрытые потери.
Поля фактов · special:специальное условие;fixedSum:размер в соглашении;startDay:срок по общему;loss:потери;cut:день
Поля ведомости · paid:уплата;amount:Д в пользу П;hasDuty:обязанность
После платежа фиксированные 800 не зависят от обычного срока и потерь. Без платежа требование ещё не возникло.
Содержание особого условия вводится как текст соглашения. Сама применимость договора в этом примере не оспаривается. -/
def docketKey : String := "Передача прав от К к П по обязательству Д «поставка». Неуплаченная цена 3600. Данные о принятых платежах исходят из одного журнала, расчёт на конец дня · Внутреннее соглашение Д с П по той же выплате"

def inputs : List Input :=
  [hearing docketKey [1,800,3,10] 4 4 0,
   hearing docketKey [0,800,3,10] 4 4 0,
   hearing docketKey [1,800,5,10] 4 4 0,
   hearing docketKey [0,800,5,10] 4 4 0,
   hearing docketKey [1,800,3,50] 4 4 0,
   hearing docketKey [1,0,3,10] 4 4 0,
   hearing docketKey [1,800,3,10] 1 4 0,
   hearing docketKey [0,800,3,50] 4 4 0,
   hearing docketKey [0,800,3,0] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let fixedSum := ev.history.2.getD 1 0
  let startDay := ev.history.2.getD 2 0
  let loss := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let f := supplyFile 3600 0 1
  let rule : InternalRule := if on special then .special fixedSum else .statutory
  match f.againstDebtor cut startDay (.originalTerms 5) loss rule with
  | .ok none => one [f.paid cut,0,0]
  | .ok (some ⟨"Д","П",.perform n⟩) => one [f.paid cut,n,1]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let special := ev.history.2.getD 0 0
  let fixedSum := ev.history.2.getD 1 0
  let startDay := ev.history.2.getD 2 0
  let loss := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let p := bit (cut≥2)
  let n := p*(special*fixedSum+(1-special)*bit (startDay≤cut)*(3605+loss))
  one [p*3600,n,bit (0<n)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let special := ev.history.2.getD 0 0
  let fixedSum := ev.history.2.getD 1 0
  match sheet with
  | [paid,amount,hasDuty] =>
    hasDuty==bit (amount>0) && (special==0 || paid==0 || amount==fixedSum)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3600,800,1]],[[3600,3615,1]],[[3600,800,1]],[[3600,0,0]],[[3600,800,1]],[[3600,0,0]],[[0,0,0]],[[3600,3655,1]],[[3600,3605,1]]] := by
  rw [trial.replay checked]
  rfl
end P110

end Obligations.Audit.Trial272.Subrogation
