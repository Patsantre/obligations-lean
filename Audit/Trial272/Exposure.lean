import Audit.Trial272.Kernel
import Audit.BookCapLocal
import Audit.BookRecoursePayment
import Audit.BookRecourseTests
import Obligations.IndependentGuarantee

namespace Obligations.Audit.Trial272.Exposure
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee

namespace P145
/- 3.22/1 · 192:16 · Obligations.IndependentGuarantee.exposureBounds
Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Остаток по одному вызову в общей гарантии
Сарбаш об ограничении суммы гарантии. В модели отдельно учитываются ранее исполненная часть конкретного вызова и общий расход лимита.
Другой вызов оплачен в 14. Текущий предъявлен в 15, частично оплачен в 16. Реквизиты второй квитанции проверяются на соответствие этой гарантии. Срез в 17.
Поля фактов · ask:сумма вызова;paidHere:по этому;paidOther:по другому;correct:квитанция этого документа
Поля ведомости · room:свободный лимит;requestLeft:остаток вызова;payable:сейчас;afterPay:останется лимита
Меньший из остатка лимита и невыполненной части вызова определяет выплату. Другой вызов потребляет лимит, но не уменьшает сумму этого требования.
Проверен фиксированный лимит с двумя поступлениями. Платежи принципала по основному договору не образуют записи о выплате гарантом. -/
def docketKey : String := "Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Остаток по одному вызову в общей гарантии"

def inputs : List Input :=
  [hearing docketKey [300,40,150,1] 17 17 0,
   hearing docketKey [200,40,150,1] 17 17 0,
   hearing docketKey [300,40,150,0] 17 17 0,
   hearing docketKey [300,40,0,1] 17 17 0,
   hearing docketKey [300,40,360,1] 17 17 0,
   hearing docketKey [40,40,150,1] 17 17 0,
   hearing docketKey [300,0,150,1] 17 17 0]

def actual (ev : Input) : Outcomes :=
  let ask := ev.history.2.getD 0 0
  let paidHere := ev.history.2.getD 1 0
  let paidOther := ev.history.2.getD 2 0
  let correct := ev.history.2.getD 3 0
  let q := {BookPromise.call (.money "RUB") with requested := ask}
  let earlier : Receipt String String := ⟨"г","иной","банк","фонд",.money "RUB",14,paidOther⟩
  let now : Receipt String String := ⟨if on correct then "г" else "чужая","вызов","банк","фонд",.money "RUB",16,paidHere⟩
  let c : Case String String := {sentOn := some 12,receipts := [earlier,now]}
  match BookPromise.promise.exposure c q 17 with
  | .ok (some z) => one [z.remainingLimit,ask-paidHere*correct,z.onDemand,z.remainingLimit-z.onDemand]
  | .ok none => one [0,ask-paidHere*correct,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let ask := ev.history.2.getD 0 0
  let paidHere := ev.history.2.getD 1 0
  let paidOther := ev.history.2.getD 2 0
  let correct := ev.history.2.getD 3 0
  let paid := paidHere*correct
  let available := 400-paidOther-paid
  let due := min (400-paidOther) ask - paid
  one [available,ask-paid,due,available-due]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paidHere := ev.history.2.getD 1 0
  let paidOther := ev.history.2.getD 2 0
  let correct := ev.history.2.getD 3 0
  match sheet with
  | [room,requestLeft,payable,afterPay] =>
    payable≤requestLeft && afterPay+payable==room && room+paidOther+paidHere*correct==400
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[210,260,210,0]],[[210,160,160,50]],[[250,300,250,0]],[[360,260,260,100]],[[0,260,0,0]],[[210,0,0,210]],[[250,300,250,0]]] := by
  rw [trial.replay checked]
  rfl
end P145

namespace P146
/- 3.22/2 · 192:32 · Obligations.Audit.BookCap.limited
Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Предел ответственности за собственную задержку банка
Сарбаш различает выплату и ответственность банка. Бремя доказывания отсутствия умысла отдельно отражено в профилях GuarantorLiability.
Проценты 8, убытки от той же задержки 12, прочие расходы 3. Условный остаток оговорённого предела относится только к ответственности. Состояния 0 доказано отсутствие, 1 умысел, 2 не доказано в суде, 3 ещё открыто.
Поля фактов · room:предел;conduct:состояние;delay:потери;clause:оговорка
Поля ведомости · beforeLimit:полный размер;known:размер определён;amount:банк фонду;cutOff:отсечено
При полном размере 15 предел 10 помогает только доказавшему отсутствие умысла. Если предел не срезает сумму, незавершённая оценка доказательств не мешает расчёту.
Значение known=0 сохраняет спор о размере. Иные условия ограничения и неустойка в расчёт не входят. -/
def docketKey : String := "Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Предел ответственности за собственную задержку банка"

def inputs : List Input :=
  [hearing docketKey [10,0,12,1] 20 20 0,
   hearing docketKey [10,1,12,1] 20 20 0,
   hearing docketKey [10,2,12,1] 20 20 0,
   hearing docketKey [10,3,12,1] 20 20 0,
   hearing docketKey [15,3,12,1] 20 20 0,
   hearing docketKey [10,0,12,0] 20 20 0,
   hearing docketKey [10,0,4,1] 20 20 0,
   hearing docketKey [20,0,12,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let room := ev.history.2.getD 0 0
  let conduct := ev.history.2.getD 1 0
  let delay := ev.history.2.getD 2 0
  let clause := ev.history.2.getD 3 0
  let how : GuarantorLiability.Conduct := match conduct with | 0 => .absenceOfIntentProved | 1 => .intentional | 2 => .absenceNotProvedInCourt | _ => .unresolved
  let g := BookCap.gross ⟨8,delay,3⟩
  match GuarantorLiability.applyLimit g (if on clause then some room else none) how with
  | .ok a => one [g,1,a,g-a]
  | .error .limit => one [g,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let room := ev.history.2.getD 0 0
  let conduct := ev.history.2.getD 1 0
  let delay := ev.history.2.getD 2 0
  let clause := ev.history.2.getD 3 0
  let raw := 11+(delay-8)
  let diff := clause*(raw-room)
  if conduct==3 && diff>0 then one [raw,0,0,0] else
  let withheld := bit (conduct==0)*diff
  one [raw,1,raw-withheld,withheld]

def balance (ev : Input) (sheet : Record) : Bool :=
  let conduct := ev.history.2.getD 1 0
  match sheet with
  | [beforeLimit,known,amount,cutOff] =>
    amount+cutOff==beforeLimit*known && (cutOff==0 || conduct==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[15,1,10,5]],[[15,1,15,0]],[[15,1,15,0]],[[15,0,0,0]],[[15,1,15,0]],[[15,1,15,0]],[[11,1,10,1]],[[15,1,15,0]]] := by
  rw [trial.replay checked]
  rfl
end P146

namespace P150
/- 3.24/1 · 195:42 · Obligations.Audit.BookRecourse.formula
Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Распределение выплаты банка между тремя основаниями покрытия
Сарбаш о кредитном и страховом вариантах. Расчёт превышения с общим пределом и частным согласием — реконструкция.
Уплачено 130 из собственных средств. Из текста вызова следуют 90. Покрытие надлежащей части 1 кредитное, 0 страховое. Принципал отдельно разрешил выплатить до указанной общей величины.
Поля фактов · cap:предел превышения;permission:личное согласие;credit:кредитная модель
Поля ведомости · properShare:надлежащее;agreed:по общему соглашению;extra:дополнительное согласие;due:от принципала;risk:банк несёт
Согласие 115 дополняет сверхлимитное покрытие 15 лишь на 10. В страховом варианте 90 остаются на риске банка. Согласованный предел 40 исчерпывает всё превышение.
Состав надлежащей части проверяется в следующем опыте. Текст о покрытии превышения действует отдельно в обеих моделях. -/
def docketKey : String := "Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Распределение выплаты банка между тремя основаниями покрытия"

def inputs : List Input :=
  [hearing docketKey [15,115,1] 20 20 0,
   hearing docketKey [15,100,1] 20 20 0,
   hearing docketKey [15,115,0] 20 20 0,
   hearing docketKey [0,115,1] 20 20 0,
   hearing docketKey [40,115,1] 20 20 0,
   hearing docketKey [45,115,1] 20 20 0,
   hearing docketKey [0,90,1] 20 20 0,
   hearing docketKey [0,90,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let cap := ev.history.2.getD 0 0
  let permission := ev.history.2.getD 1 0
  let credit := ev.history.2.getD 2 0
  let r : Cover.Rules := {proper := if on credit then .full else .none,irregular := .upTo cap}
  let x := r.performance 130 90 permission
  let n := x.proper+x.byAgreement+x.byConsent
  one [x.proper,x.byAgreement,x.byConsent,n,130-n]

def separate (ev : Input) : Outcomes :=
  let cap := ev.history.2.getD 0 0
  let permission := ev.history.2.getD 1 0
  let credit := ev.history.2.getD 2 0
  let a := 90*credit
  let b := min cap 40
  let c := max b (permission-90)
  one [a,b,c-b,a+c,130-a-c]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [properShare,agreed,extra,due,risk] =>
    properShare+agreed+extra==due && due+risk==130 && agreed+extra≤40
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[90,15,10,115,15]],[[90,15,0,105,25]],[[0,15,10,25,105]],[[90,0,25,115,15]],[[90,40,0,130,0]],[[90,40,0,130,0]],[[90,0,0,90,40]],[[0,0,0,0,130]]] := by
  rw [trial.replay checked]
  rfl
end P150

namespace P151
/- 3.24/2 · 196:30 · Obligations.Audit.BookRecourse.consent
Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Надлежащее исполнение и одобрение той же выплаты
Сарбаш. Без общего покрытия отклонений учитываем надлежащее и индивидуально согласованное без повторного возмещения.
Платёж 130 по вызову. При лимите 400 нет других списаний. Разрешение относится к общей величине, кредитная модель. Ни одного готового размера возмещения на входе нет.
Поля фактов · asked:заявлено;paid:уплачено;allowed:разрешено
Поля ведомости · proper:надлежащее;additional:по согласию;due:возмещение;loss:собственный риск
Обычная часть 90 плюс 20 по согласию на 110 дают всего 110. Согласие меньше надлежащей части не уменьшает её, больше выплаты не создаёт обогащения.
Не оценивается возмещение санкций за вину банка. Неиспользуемое поле expected в модели BookRecourse.Line служит наблюдениям обратной задачи и здесь всегда ноль. -/
def docketKey : String := "Фонд обращается к банку по гарантии «г», номинал 400. Обязанность по гарантии, ответственность за свою просрочку и возмещение от принципала рассматриваются раздельно · Надлежащее исполнение и одобрение той же выплаты"

def inputs : List Input :=
  [hearing docketKey [90,130,110] 20 20 0,
   hearing docketKey [90,130,60] 20 20 0,
   hearing docketKey [90,130,160] 20 20 0,
   hearing docketKey [90,70,110] 20 20 0,
   hearing docketKey [130,130,110] 20 20 0,
   hearing docketKey [90,0,110] 20 20 0,
   hearing docketKey [0,130,110] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let asked := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let allowed := ev.history.2.getD 2 0
  let need := (netExposure 400 0 0 asked).onDemand
  let x : BookRecourse.Line := ⟨paid,need,allowed,0⟩
  let n := BookRecourse.covered .full 0 x
  one [BookRecourse.base x,n-BookRecourse.base x,n,paid-n]

def separate (ev : Input) : Outcomes :=
  let asked := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let allowed := ev.history.2.getD 2 0
  let q := min paid asked
  let lossN := paid-max asked allowed
  one [q,paid-q-lossN,paid-lossN,lossN]

def balance (ev : Input) (sheet : Record) : Bool :=
  let asked := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [proper,additional,due,loss] =>
    due+loss==paid && due==proper+additional && proper≤asked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[90,20,110,20]],[[90,0,90,40]],[[90,40,130,0]],[[70,0,70,0]],[[130,0,130,0]],[[0,0,0,0]],[[0,110,110,20]]] := by
  rw [trial.replay checked]
  rfl
end P151

end Obligations.Audit.Trial272.Exposure
