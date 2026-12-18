import Audit.Trial272.Kernel
import Audit.BookIndemnifyTests
import Audit.BookPointLossBack
import Obligations.Indemnity
import Obligations.IndemnityExamples

namespace Obligations.Audit.Trial272.IndemnityCases
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Indemnity
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
abbrev C := Case String String
def t (d : Nat) : Moment := ⟨d,0⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
def clause : Agreement String String := {
  contract := "продажа 100% доли",id := "расходы по старым искам",debtor := "продавец",creditor := "покупатель",
  agreed := t 2,kind := .participationInterest,bothInBusiness := no,individualParty := yes,
  explicitIndemnity := yes,clauseConcluded := yes,clauseValid := yes,risk := "иск по прежней операции",target := "общество",
  protectedLosses := [("судебные расходы","общество")],currency := "рубль",price := some (.measured 8000 (some 80000))}
def ref (a : Agreement String String) : Damages.Ref String String :=
  ⟨a.contract,a.id,"первый случай",a.debtor,a.creditor,t 5⟩
def event (a : Agreement String String) : Event String String :=
  ⟨ref a,a.risk,a.target,.decided true (t 5),yes,yes,no⟩
def loss (r : Damages.Ref String String) (id kind who : String) (time : Timing) (n : Nat) : Loss String String :=
  ⟨r,id,kind,who,time,yes,yes,yes,.established n (t 9)⟩
def lawyers := loss (ref clause) "защита" "судебные расходы" clause.target (.incurred (t 7)) 90000
def experts := loss (ref clause) "экспертиза" "судебные расходы" clause.target (.future (t 25) (t 9)) 30000
def payment (a : Agreement String String) (id : String) (d n : Nat)
    (split : Option (List (String × Nat)) := some []) : Cash String String :=
  ⟨ref a,id,a.currency,t d,t d,a.debtor,a.creditor,n,.indemnity split⟩
def returned : Cash String String :=
  ⟨ref clause,"возврат пошлины",clause.currency,t 8,t 9,"казначейство",clause.target,10000,.restoration lawyers.id⟩
def part := payment clause "первый платёж" 11 25000
def corporate : C := {
  clause,event := event clause,market := {place := "Москва",currency := clause.currency},
  losses := [lawyers,experts],cash := [returned,part],completeThrough := t 40}
def enlarged (proof : Evidence) (decision : Option Nat) (closed := some (t 19)) : C :=
  {corporate with review := some ⟨proof,closed,decision.map (fun n => ⟨ref clause,t 20,80000,n⟩)⟩}
def exportTerm : Agreement String String := {clause with
  contract := "экспорт станков",id := "экспортный запрет",kind := .other,bothInBusiness := yes,individualParty := no,
  risk := "запрет вывоза",target := clause.debtor,protectedLosses := [("расходы","покупатель")],price := some (.fixed 60000)}
def expense := {lawyers with
  ref := ref exportTerm,kind := "расходы",bearer := exportTerm.creditor,value := .judicial none}
def exportCase : C := {corporate with
  clause := exportTerm,event := event exportTerm,losses := [expense],cash := []}
def works : Agreement String String := {exportTerm with
  contract := "субподряд",id := "риск повреждения",debtor := "генподрядчик",creditor := "субподрядчик",
  risk := "повреждение оборудования",target := "субподрядчик",protectedLosses := [("имущество","субподрядчик")],
  price := some (.measured 10000 none)}
def harm := loss (ref works) "ремонт" "имущество" works.creditor (.incurred (t 7)) 100000
def tortRef : Damages.Ref String String := ⟨"причинение вреда","возмещение","повреждение","крановщик",works.creditor,t 5⟩
def tort : ThirdPartyClaim String String := ⟨ref works,tortRef,"требование к крановщику",yes,yes⟩
def tortLoss : Damages.File String String := {
  ref := tortRef,market := corporate.market,completeThrough := t 40,
  heads := [⟨"самостоятельный размер вреда",t 7,yes,.actual (.established 70000 (t 8))⟩]}
def paidByWrongdoer (name : String) (d n : Nat) : Cash String String :=
  ⟨ref works,name,works.currency,t d,t d,tortRef.debtor,works.creditor,n,.restoration harm.id⟩
def direct := paidByWrongdoer "прямая выплата" 9 10000
def onRetained := paidByWrongdoer "по остатку" 14 5000
def advance := payment works "платёж А" 12 35000 (some [(tort.right,35000)])
def rest := payment works "платёж Б" 16 40000 (some [(tort.right,40000)])
def equipment : C := {exportCase with
  clause := works,event := event works,losses := [harm],cash := [rest,direct,onRetained,advance]}

abbrev Ledger := ClaimTransfer.File String String String
def record (p : Cash String String) (retained : Nat) : ClaimTransfer.Entry String (ClaimTransfer.Posting String String String) :=
  ⟨tort.right,p.id,p.paid,.payAllocated ⟨p.payer,p.recipient,p.currency,p.amount,false⟩ retained⟩
def original : Ledger := {
  claim := ⟨tort.right,tortRef.debtor,works.creditor,works.currency,70000,true,.ordinary⟩,opening := t 8,completeThrough := t 40,
  proposal := {id := "А",move := ⟨tort.right,tortRef.debtor,works.creditor,works.debtor,t 12⟩,route := .agreement false false},
  payments := [record direct 0,record onRetained 5000]}
def continuation : Ledger := {original with
  opening := t 15,proposal := {original.proposal with id := "Б",move := {original.proposal.move with effective := t 16}},
  payments := []}

def coverage (c : C) :=
  match c.covered (t 16) (t 30),c.awarded (t 16) (t 30),c.balance (t 16) (t 30) with
  | .ok x,.ok y,.ok z => one [bit x,y,z]
  | .error .agreement,_,_ => one [2,0,0]
  | _,_,_ => []

namespace P246
/- 5.16/1 · 302:22 · Obligations.Audit.BookIndemnify.contrast
Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Неустановленная вторая потеря по оговорке
Сарбаш о размере возмещения. Варианты неизвестного факта реконструируются подтверждением и отклонением второй статьи.
В уменьшенной продаже доли две статьи равного размера. Первая установлена. Условие устанавливает твёрдую сумму или 100% подтверждённых потерь в пределах лимита. 2 означает неизвестность второй статьи.
Поля фактов · fixedN:фиксировано;n:каждая статья;capN:сумма или предел;extra:вторая установлена
Поля ведомости · status:1 определено 2 зависит от факта;amount:возможная сумма
При 40 и 40 с пределом 80 исходы 40 и 80. Твёрдая цена либо достигнутый предел делают вторую потерю несущественной.
Второй расход имеет фиксированную величину при его наличии. Множество не является непрерывным интервалом оценок. -/
def docketKey : String := "Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Неустановленная вторая потеря по оговорке"

def inputs : List Input :=
  [hearing docketKey [0,40,80,2] 15 20 0,
   hearing docketKey [1,40,80,2] 15 20 0,
   hearing docketKey [0,80,80,2] 15 20 0,
   hearing docketKey [0,40,80,0] 15 20 0,
   hearing docketKey [0,40,80,1] 15 20 0,
   hearing docketKey [0,40,40,2] 15 20 0,
   hearing docketKey [0,79,80,2] 15 20 0]

def actual (ev : Input) : Outcomes :=
  let fixedN := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let extra := ev.history.2.getD 3 0
  let askLoss := BookIndemnify.calculate (on fixedN) n capN
  match askLoss (if extra==2 then .pending else .decided (on extra) (t 9)) with
  | .ok k => one [1,k]
  | .error (.loss "B") =>
    match askLoss no,askLoss yes with
    | .ok a,.ok b => [[2,a],[2,b]]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let fixedN := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let extra := ev.history.2.getD 3 0
  let low := if fixedN==1 then capN else min capN n
  let high := if fixedN==1 then capN else min capN (2*n)
  if extra==2 && low<high then [[2,low],[2,high]] else one [1,if extra==1 then high else low]

def balance (ev : Input) (sheet : Record) : Bool :=
  let fixedN := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let extra := ev.history.2.getD 3 0
  match sheet with
  | [status,amount] =>
    amount≤capN && (status==1 || (extra==2 && fixedN==0 && n<capN))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,40],[2,80]],[[1,80]],[[1,80]],[[1,40]],[[1,80]],[[1,40]],[[2,79],[2,80]]] := by
  rw [trial.replay checked]
  rfl
end P246

namespace P247
/- 5.16/2 · 305:28 · Obligations.Audit.BookPointLoss.noOrder
Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Договорный расчёт, корректировка и зачёт платежа
Сарбаш об ограниченных основаниях уменьшения. Модель проверяет данные представленного судебного решения.
Договорная сумма неизвестна программе до оценки двух потерь. При рассмотрении вопроса об умышленном увеличении подтверждение датировано до закрытия исследования 19, акт известен 20. В отсутствие обращения эта процедура не открывается даже при наличии сведений об умысле.
Поля фактов · issueN:поставлен вопрос;intentN:умышленное увеличение;rulingN:оставлено судом 0 нет акта;seen:известно по
Поля ведомости · gross:по договору;award:после проверки;balanceN:остаток;missing:требуется решение
Без пересмотра 80000 сохраняются, к уплате 55000. Акт о 65000 оставляет 40000. До него при доказанном умысле сумма ожидает решения.
Применимость пересмотра проверяется отдельно от размера судейского усмотрения. -/
def docketKey : String := "Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Договорный расчёт, корректировка и зачёт платежа"

def inputs : List Input :=
  [hearing docketKey [0,0,0] 16 30 0,
   hearing docketKey [1,0,0] 16 30 0,
   hearing docketKey [1,1,0] 16 30 0,
   hearing docketKey [1,1,65000] 16 30 0,
   hearing docketKey [1,1,65000] 16 19 0,
   hearing docketKey [1,1,80000] 16 30 0,
   hearing docketKey [1,1,65000] 16 20 0,
   hearing docketKey [0,1,0] 16 30 0]

def actual (ev : Input) : Outcomes :=
  let issueN := ev.history.2.getD 0 0
  let intentN := ev.history.2.getD 1 0
  let rulingN := ev.history.2.getD 2 0
  let c := if on issueN then enlarged (if on intentN then yes else no) (if on rulingN then some rulingN else none) else corporate
  match c.contractAmount ev.cut ev.knownThrough,c.awarded ev.cut ev.knownThrough,c.balance ev.cut ev.knownThrough with
  | .ok g,.ok a,.ok b => one [g,a,b,0]
  | .ok g,.error .ruling,.error .ruling => one [g,0,0,1]
  | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let issueN := ev.history.2.getD 0 0
  let intentN := ev.history.2.getD 1 0
  let rulingN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  let x := min 80000 ((90000+30000-10000)*8/10)
  if issueN*intentN==0 then one [x,x,x-25000,0] else if rulingN==0 || seen<20 then one [x,0,0,1]
  else one [x,rulingN,rulingN-25000,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let issueN := ev.history.2.getD 0 0
  match sheet with
  | [gross,award,balanceN,missing] =>
    award≤gross && (missing==1 || balanceN+25000==award) && (issueN==1 || award==gross)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[80000,80000,55000,0]],[[80000,80000,55000,0]],[[80000,0,0,1]],[[80000,65000,40000,0]],[[80000,0,0,1]],[[80000,80000,55000,0]],[[80000,65000,40000,0]],[[80000,80000,55000,0]]] := by
  rw [trial.replay checked]
  rfl
end P247

namespace P248
/- 5.16/3 · 306:31 · Obligations.Indemnity.autonomousClause
Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Автономность оговорки при пороке основного договора
Сарбаш об автономности с возможностью согласовать зависимость.
Оговорка отдельно заключена и действительна, если не отмечен её собственный порок. 0 основной договор без пороков, 1 недействителен, 2 не заключён, 3 факты не выяснены.
Поля фактов · autonomy:автономна;defect:основной договор;own:действительна оговорка
Поля ведомости · status:1 покрыто 0 нет 2 нужны сведения;award:на сумму;balanceN:остаток
При автономности неопределённость о договоре не влияет на 55000. Недействительность самого условия исключает выплату.
Зависимость от двух видов порока в этой серии задана одним текстом условия. Основания возврата уже уплаченного здесь не решаются. -/
def docketKey : String := "Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Автономность оговорки при пороке основного договора"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 16 30 0,
   hearing docketKey [0,1,1] 16 30 0,
   hearing docketKey [1,2,1] 16 30 0,
   hearing docketKey [0,2,1] 16 30 0,
   hearing docketKey [1,3,1] 16 30 0,
   hearing docketKey [0,3,1] 16 30 0,
   hearing docketKey [0,0,1] 16 30 0,
   hearing docketKey [1,1,0] 16 30 0]

def actual (ev : Input) : Outcomes :=
  let autonomy := ev.history.2.getD 0 0
  let defect := ev.history.2.getD 1 0
  let own := ev.history.2.getD 2 0
  let c := {clause with survivesInvalidity := on autonomy,survivesNonConclusion := on autonomy,clauseValid := if on own then yes else no}
  let test := fun n => if defect==3 then Evidence.pending else .decided (defect==n) (t 10)
  coverage {corporate with clause := c,baseInvalid := test 1,baseNotConcluded := test 2}

def separate (ev : Input) : Outcomes :=
  let autonomy := ev.history.2.getD 0 0
  let defect := ev.history.2.getD 1 0
  let own := ev.history.2.getD 2 0
  if own==0 then one [0,0,0] else if autonomy==1 || defect==0 then one [1,80000,55000]
  else if defect==3 then one [2,0,0] else one [0,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,award,balanceN] =>
    award==80000*bit (status==1) && balanceN==award-25000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,80000,55000]],[[0,0,0]],[[1,80000,55000]],[[0,0,0]],[[1,80000,55000]],[[2,0,0]],[[1,80000,55000]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P248

namespace P249
/- 5.16/4 · 307:31 · Obligations.Audit.BookPointLoss.third
Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Крановщик и два перехода части требования
Сарбаш о третьем лице. Денежная реконструкция двух переходов по модели статутной уступки главы 4.
Вред 70000 по самостоятельному требованию, причинитель возместил 10000 к 9 и 5000 к 14. Генподрядчик выплатил по оговорке 35000 к 12 и 40000 к 16. Проверяется адресат деликтного дела.
Поля фактов · actor:0 крановщик 1 генподрядчик 2 субподрядчик;wrongful:неправомерность;cut:срез
Поля ведомости · invalid:не третье лицо;victim:осталось у потерпевшего;holder:перешло возместившему;paidN:погашено причинителем
При двух выплатах к генподрядчику переходит всего 55000 из оставшихся после выплат причинителя. Стороны оговорки не принимаются вместо крановщика.
Для отказа по составу лиц дополнительно проверяется общий критерий до чтения выписки. Отрицательный признак исследует запрет перехода при данной внешней сумме. -/
def docketKey : String := "Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Крановщик и два перехода части требования"

def inputs : List Input :=
  [hearing docketKey [0,1] 16 30 0,
   hearing docketKey [1,1] 16 30 0,
   hearing docketKey [2,1] 16 30 0,
   hearing docketKey [0,1] 11 30 0,
   hearing docketKey [0,1] 12 30 0,
   hearing docketKey [0,0] 16 30 0,
   hearing docketKey [0,0] 12 30 0]

def actual (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let wrongful := ev.history.2.getD 1 0
  let who := if actor==1 then works.debtor else if actor==2 then works.creditor else tortRef.debtor
  let r := {tortRef with debtor := who}
  let d := {tort with original := r,wrongfulAct := if on wrongful then yes else no}
  let ledger := {original with claim := {original.claim with debtor := who},proposal := {original.proposal with move := {original.proposal.move with debtor := who}}}
  match equipment.title d {tortLoss with ref := r} (some ⟨r,.liable⟩) ledger [continuation] ev.cut ev.knownThrough with
  | .ok out => one [0,out.victim,out.indemnifier,out.discharged]
  | .error .scope => one [1,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let wrongful := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if actor>0 then one [1,0,0,0] else
  let p := if cut<14 then 10000 else 15000
  let f := (if cut≥12 then 35000 else 0)+(if cut≥16 then 40000 else 0)
  let n := wrongful*min (70000-p) f
  one [0,70000-p-n,n,p]

def balance (ev : Input) (sheet : Record) : Bool :=
  let actor := ev.history.2.getD 0 0
  match sheet with
  | [invalid,victim,holder,paidN] =>
    victim+holder+paidN==70000*(1-invalid) && (invalid==1)==(actor>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,55000,15000]],[[1,0,0,0]],[[1,0,0,0]],[[0,60000,0,10000]],[[0,25000,35000,10000]],[[0,55000,0,15000]],[[0,60000,0,10000]]] := by
  rw [trial.replay checked]
  rfl

theorem rejected (c : C) (d : ThirdPartyClaim String String) (f : Damages.File String String)
    (b : Option (Damages.Breach String String)) (x : Ledger) (xs : List Ledger) (u v : Moment)
    (same : f.ref.debtor = c.event.ref.debtor ∨ f.ref.debtor = c.event.ref.creditor) :
    c.transfers d f b x xs u v = .error .scope := BookPointLoss.third c d f b x xs u v same
end P249

namespace P250
/- 5.16/5 · 308:36 · Obligations.Audit.BookPointLoss.individual
Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Гражданин и вид договора
Сарбаш о допустимости условия. Четыре класса договоров из примера проекта.
В серии меняется только квалификация соглашения при тех же денежных данных либо один признак сторон. 0 обычный, 1 корпоративный, 2 акции, 3 доля.
Поля фактов · kindN:вид;person:гражданин;biz:предприниматели обе стороны
Поля ведомости · status:покрыто;award:сумма;balanceN:остаётся
При гражданине вне общего предпринимательского режима защищены три специальных вида. Для обычного требуется самостоятельное основание.
Эти типы по действующей реализации используются как отдельные квалификации одного денежного примера. -/
def docketKey : String := "Дела из IndemnityExamples. По продаже доли расходы по старому иску относятся к обществу. В полном примере расходы 90000 и 30000, возврат 10000, покрытие 80% с пределом 80000, перечислены 25000. Отдельное дело о ремонте оборудования содержит другой набор платежей. · Гражданин и вид договора"

def inputs : List Input :=
  [hearing docketKey [3,1,0] 16 30 0,
   hearing docketKey [0,1,0] 16 30 0,
   hearing docketKey [1,1,0] 16 30 0,
   hearing docketKey [2,1,0] 16 30 0,
   hearing docketKey [3,0,0] 16 30 0,
   hearing docketKey [0,1,1] 16 30 0,
   hearing docketKey [3,0,1] 16 30 0]

def actual (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let person := ev.history.2.getD 1 0
  let biz := ev.history.2.getD 2 0
  let kind : ContractKind := match kindN with | 1 => .corporate | 2 => .shares | 3 => .participationInterest | _ => .other
  let c := {clause with kind,individualParty := if on person then yes else no,bothInBusiness := if on biz then yes else no}
  coverage {corporate with clause := c}

def separate (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let person := ev.history.2.getD 1 0
  let biz := ev.history.2.getD 2 0
  let ok := bit (biz==1 || (kindN>0 && person==1))
  one [ok,80000*ok,55000*ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,award,balanceN] =>
    award==80000*status && balanceN==55000*status
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,80000,55000]],[[0,0,0]],[[1,80000,55000]],[[1,80000,55000]],[[0,0,0]],[[1,80000,55000]],[[1,80000,55000]]] := by
  rw [trial.replay checked]
  rfl
end P250

end Obligations.Audit.Trial272.IndemnityCases
