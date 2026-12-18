import Audit.Trial272.Kernel
import Audit.BookDebtFormCore
import Audit.BookDebtFormTests
import Audit.BookIncomingTests
import Audit.BookIncomingTwin
import Audit.BookInvokeTests

namespace Obligations.Audit.Trial272.Takeover
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open DebtAssumption BookIncoming
def whyN (v : Decision) : Nat :=
  match v.finding with
  | .noConsent => 1 | .awaitingNotice => 2 | .notYetEffective => 3 | .transferred => 4 | .notAgreed => 5 | _ => 9

namespace P193
/- 4.12/1 · 238:32 · Obligations.Audit.BookIncoming.twin
Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Два способа оформления между должниками
Сарбаш о согласии кредитора. Сопоставление с предварительным согласием по правилам модели.
Согласие по совершённой сделке или согласие 1 с последующим сообщением. В каждой паре дата доставки одинакова.
Поля фактов · deliveryN:доставка;delay:не раньше;cut:срез
Поля ведомости · directN:прямой путь 1 нет согласия 3 отсрочка 4 переход 5 нет договора;priorN:предварительный 2 нет сообщения;oldN:обязан 6;newN:обязан 7;starts:момент перехода
Лишь до доставки при наличии договора основания ожидания различны. После доставки смена должника синхронна.
Сравниваются две альтернативные истории, прямое и предварительное согласия в них не смешиваются. -/
def docketKey : String := "Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Два способа оформления между должниками"

def inputs : List Input :=
  [hearing docketKey [4,6] 6 10 0,
   hearing docketKey [4,6] 3 10 0,
   hearing docketKey [4,6] 4 10 0,
   hearing docketKey [4,6] 1 10 0,
   hearing docketKey [4,3] 6 10 0,
   hearing docketKey [7,6] 6 10 0,
   hearing docketKey [7,6] 7 10 0]

def actual (ev : Input) : Outcomes :=
  let deliveryN := ev.history.2.getD 0 0
  let delay := ev.history.2.getD 1 0
  let a := deal ⟨false,false,false⟩ (some (atDay delay))
  let x := a.decide (direct a (atDay 2) (atDay 10) (some (atDay deliveryN))) ev.cut ev.knownThrough
  let y := a.decide (advance a (atDay 2) (atDay 10) (atDay 1) (some (atDay deliveryN))) ev.cut ev.knownThrough
  match x,y with
  | .ok u,.ok v => if u.mode == v.mode && u.effective == v.effective then
      one [whyN u,whyN v,bit u.mode.owesOriginal,bit v.mode.owesIncoming,(u.effective.map Surety.Moment.day).getD 0]
    else []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let deliveryN := ev.history.2.getD 0 0
  let delay := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let d := if cut<2 then 5 else if cut<deliveryN then 1 else if cut<delay then 3 else 4
  one [d,if d==1 then 2 else d,bit (d != 4),bit (d==4),if d==4 then max delay deliveryN else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [directN,priorN,oldN,newN,starts] =>
    oldN+newN==1 && (directN==priorN || (directN==1 && priorN==2)) && (starts>0)==(newN==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[4,4,0,1,6]],[[1,2,1,0,0]],[[3,3,1,0,0]],[[5,5,1,0,0]],[[4,4,0,1,4]],[[1,2,1,0,0]],[[4,4,0,1,7]]] := by
  rw [trial.replay checked]
  rfl
end P193

namespace P194
/- 4.12/2 · 239:37 · Obligations.Audit.BookIncoming.pending
Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Предварительное согласие не заменяет сообщение
Сарбаш. В примере действуют предварительное согласие и отсрочка до шестого дня.
Сообщение о совершённом переводе доставлено и подтверждено одновременно. Проверяется ссылка на редакцию сделки.
Поля фактов · letterDay:день сообщения;rev:редакция;cut:срез
Поля ведомости · reason:2 ожидается сообщение 3 отсрочка 4 переход;liable:должник;starts:начало действия
Отсрочка применяется только при сообщении о данной редакции. До этого прежний должник сохраняется.
Дата отправления и дата получения совпадают, уклонение не моделируется. -/
def docketKey : String := "Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Предварительное согласие не заменяет сообщение"

def inputs : List Input :=
  [hearing docketKey [4,4] 6 10 0,
   hearing docketKey [4,4] 3 10 0,
   hearing docketKey [4,4] 4 10 0,
   hearing docketKey [4,4] 5 10 0,
   hearing docketKey [4,9] 6 10 0,
   hearing docketKey [7,4] 6 10 0,
   hearing docketKey [7,4] 7 10 0]

def actual (ev : Input) : Outcomes :=
  let letterDay := ev.history.2.getD 0 0
  let rev := ev.history.2.getD 1 0
  let a := deal ⟨false,false,false⟩ (some (atDay 6))
  let f := advance a (atDay 2) ev.knownThrough (atDay 1) (some (atDay letterDay))
  let rows := f.messages.map fun m => {m with ref := {m.ref with version := rev}}
  match a.decide {f with messages := rows} ev.cut ev.knownThrough with
  | .ok v => one [whyN v,if v.mode.owesIncoming then a.ref.incoming else a.ref.original,(v.effective.map Surety.Moment.day).getD 0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let letterDay := ev.history.2.getD 0 0
  let rev := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if letterDay>cut || rev != 4 then one [2,6,0] else if cut<6 then one [3,6,0] else one [4,7,max 6 letterDay]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [reason,liable,starts] =>
    (reason==4)==(liable==7) && (starts>0)==(liable==7) && starts≤cut
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[4,7,6]],[[2,6,0]],[[3,6,0]],[[3,6,0]],[[2,6,0]],[[2,6,0]],[[4,7,7]]] := by
  rw [trial.replay checked]
  rfl
end P194

namespace P195
/- 4.12/3 · 240:39 · Obligations.Audit.BookIncoming.modes
Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Кто отвечает кредитору после соглашения с новым должником
Сарбаш о предпринимательском переводе. При субсидиарности здесь установлен состав участников без условий взыскания.
Соглашение кредитора с принимающим долг. Кредитор и новый должник предприниматели. Проверяются статус прежнего должника и текст оговорки.
Поля фактов · termN:0 обычная 1 освобождение 2 субсидиарная;biz:предприниматель 6;cut:срез
Поля ведомости · oldN:сохраняется 6;newN:обязан 7;kindN:0 прежний 1 солидарно 2 замена 3 субсидиарно;bar:вне предпринимательского режима
В обычном случае остаются двое, освобождение исключает 6, субсидиарность изменяет порядок ответственности при том же составе.
Различия между подписантами и предпринимательским статусом не подменяют квалификацию поручительства. -/
def docketKey : String := "Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Кто отвечает кредитору после соглашения с новым должником"

def inputs : List Input :=
  [hearing docketKey [0,1] 9 10 0,
   hearing docketKey [0,0] 9 10 0,
   hearing docketKey [1,1] 9 10 0,
   hearing docketKey [2,1] 9 10 0,
   hearing docketKey [0,1] 1 10 0,
   hearing docketKey [2,0] 9 10 0,
   hearing docketKey [0,1] 2 10 0]

def actual (ev : Input) : Outcomes :=
  let termN := ev.history.2.getD 0 0
  let biz := ev.history.2.getD 1 0
  let cl : Clause := if termN==1 then .release else if termN==2 then .subsidiary else .ordinary
  let a := {deal ⟨true,on biz,true⟩ none with signers := .creditorAndIncoming,clause := cl}
  match a.decide (direct a (atDay 2) ev.knownThrough none) ev.cut ev.knownThrough with
  | .ok d =>
    let m := match d.mode with | .originalOnly => 0 | .solidary => 1 | .replacement => 2 | .subsidiary => 3
    one [bit d.mode.owesOriginal,bit d.mode.owesIncoming,m,bit (d.finding==.notBusiness)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let termN := ev.history.2.getD 0 0
  let biz := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if cut<2 then one [1,0,0,0] else if biz==0 then one [1,0,0,1] else one [bit (termN != 1),1,termN+1,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [oldN,newN,kindN,bar] =>
    oldN+newN≥1 && (kindN==0)==(newN==0) && (oldN==0)==(kindN==2) && bar+newN≤1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1,0]],[[1,0,0,1]],[[0,1,2,0]],[[1,1,3,0]],[[1,0,0,0]],[[1,0,0,1]],[[1,1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P195

namespace P196
/- 4.12/4 · 243:11 · Obligations.Audit.BookDebtForm.referral
Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Проверка формы перевода через правила уступки
Сарбаш об отсылке к форме цессии. Для третьего лица отдельно проверяется регистрация.
Письменная исходная сделка, особая форма заключения не согласована. Согласие получено 3. В деле только свидетельские показания либо независимое доказательство. Лицо 8 не осведомлено.
Поля фактов · paper:подписанная бумага;own:указан долг 2;proofN:независимое доказательство;voidN:прямое последствие недействительности;reg:регистрация
Поля ведомости · resultN:0 переход 1 недействительность 3 не хватает доказательств;effect:0 зарегистрировано 1 защита третьего 4 нет перехода 5 пробел
Документ о другом долге не подтверждает форму. Иные доказательства помогают при ограничении доказывания, при прямой недействительности результат иной.
Лицо 8 внешнее. Прямая отсылка не решает особый режим публичности. -/
def docketKey : String := "Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Проверка формы перевода через правила уступки"

def inputs : List Input :=
  [hearing docketKey [1,1,0,0,1] 9 9 0,
   hearing docketKey [1,0,0,0,1] 9 9 0,
   hearing docketKey [0,1,0,0,1] 9 9 0,
   hearing docketKey [0,1,1,0,1] 9 9 0,
   hearing docketKey [0,1,1,1,1] 9 9 0,
   hearing docketKey [0,1,1,0,0] 9 9 0,
   hearing docketKey [1,1,0,0,0] 9 9 0]

def actual (ev : Input) : Outcomes :=
  let paper := ev.history.2.getD 0 0
  let own := ev.history.2.getD 1 0
  let proofN := ev.history.2.getD 2 0
  let voidN := ev.history.2.getD 3 0
  let reg := ev.history.2.getD 4 0
  let f := BookDebtForm.sample .written .oral (if on paper then .paper true else .oral) (on own) (on proofN) (on voidN) reg
  one (BookDebtForm.run f .neitherKnewNorShouldKnow)

def separate (ev : Input) : Outcomes :=
  let paper := ev.history.2.getD 0 0
  let own := ev.history.2.getD 1 0
  let proofN := ev.history.2.getD 2 0
  let voidN := ev.history.2.getD 3 0
  let reg := ev.history.2.getD 4 0
  if paper*own==0 && voidN==1 then one [1,4] else if paper*own+proofN==0 then one [3,5] else one [0,1-reg]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [resultN,effect] =>
    (resultN==0)==(effect<2) && (resultN==3)==(effect==5) && (resultN==1)==(effect==4)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0]],[[3,5]],[[3,5]],[[0,0]],[[1,4]],[[0,1]],[[0,1]]] := by
  rw [trial.replay checked]
  rfl

theorem referral (f : ClaimTransfer.Formality.FileFacts Nat Nat) :
    BookDebtForm.a.decide (BookDebtForm.caseFile f) BookDebtForm.cut BookDebtForm.cut = BookDebtForm.viaCession f :=
  BookDebtForm.referral f
end P196

namespace P197
/- 4.13/§ · 243:29 · Obligations.Audit.BookInvoke.distinction
Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Возражения и собственное встречное требование
Сарбаш об источнике возражения. Строгое сравнение дня личного основания с переводом и отдельный тест собственного зачёта из модели.
В день 2 должник 6 освобождён. Долг 100. Новый должник 7 заявляет возражение и в отдельном варианте распоряжается суммой 70 из требования на 80 к кредитору 5.
Поля фактов · basisN:0 личное прежнего 1 неоплата за перевод 2 общее;whenN:возникло;owner:владелец встречного требования
Поля ведомости · admitted:можно сослаться;rest:после попытки зачёта;contra:встречный остаток
Раннее личное основание допустимо, право на чужой зачёт из этого не вытекает. Неоплата за перевод сама по себе не противопоставляется кредитору.
Допустимость возражения не определяет сумму уменьшения. Остатки вычислены по самостоятельному заявлению. -/
def docketKey : String := "Договор 1, требование 2, сделка 3, редакция 4, кредитор 5, прежний должник 6, принимающий долг 7. Подписи в день 2. Единый долг в каждом деле, солидарность не умножает сумму. · Возражения и собственное встречное требование"

def inputs : List Input :=
  [hearing docketKey [0,1,6] 4 4 0,
   hearing docketKey [0,2,6] 4 4 0,
   hearing docketKey [1,1,6] 4 4 0,
   hearing docketKey [2,2,6] 4 4 0,
   hearing docketKey [0,1,7] 4 4 0,
   hearing docketKey [0,2,7] 4 4 0,
   hearing docketKey [2,5,6] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let basisN := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let owner := ev.history.2.getD 2 0
  let b : Basis Nat := if basisN==0 then .individual 6 else if basisN==1 then .unpaidForAssumption else .common
  match BookInvoke.argue b whenN,BookInvoke.test 100 owner 80 70 with
  | .ok y,.ok ⟨_,debt,right⟩ => one [bit y,debt,right]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let basisN := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  let owner := ev.history.2.getD 2 0
  let n := 70 * bit (owner==7)
  one [bit (whenN≤4 && (basisN==2 || (basisN==0 && whenN<2))),100-n,80-n]

def balance (ev : Input) (sheet : Record) : Bool :=
  let basisN := ev.history.2.getD 0 0
  let whenN := ev.history.2.getD 1 0
  match sheet with
  | [admitted,rest,contra] =>
    rest==contra+20 && rest≤100 && (admitted==0 || (basisN != 1 && whenN≤4))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,80]],[[0,100,80]],[[0,100,80]],[[1,100,80]],[[1,30,10]],[[0,30,10]],[[0,100,80]]] := by
  rw [trial.replay checked]
  rfl
end P197

end Obligations.Audit.Trial272.Takeover
