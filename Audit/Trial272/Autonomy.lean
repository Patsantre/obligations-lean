import Audit.Trial272.Kernel
import Audit.BookAutonomyCutsFile
import Audit.BookAutonomyPermission
import Audit.BookAutonomySeparate
import Audit.BookAutonomyTests

namespace Obligations.Audit.Trial272.Autonomy
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Independence

namespace P124
/- 3.14/1 · 175:25 · Obligations.Audit.BookAutonomy.separate
Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Гарантия возврата по поставке 1 и вознаграждение банка
Сарбаш, самостоятельность от основного долга и вознаграждения. Срок возврата как отдельное основание предполагается установленным или неизвестным.
Покупатель 1 перечислил аванс 10 поставщику 0. Приёмки нет. Обещание банка 2 номер 101 на 25 минус внешний индекс 9. Запрошено 20. За выдачу долг 102 со сроком 2.
Поля фактов · advanceBack:возвращён аванс;fee:плата банку;basis:1 срок возврата 0 не настал 2 неизвестен;indexN:значение индекса
Поля ведомости · openBasis:основание открыто;refundDue:от 0 к 1;fees:от 0 к 2;bank:от 2 к 1
Изменения возврата и платы банку затрагивают собственные строки. Вызов сохраняется на 20 до тех пор, пока формула не снизит предел ниже 20.
Неопределённое основание возврата показано флагом. Взыскание с поставщика и выплата по гарантии здесь ещё не совершены. -/
def docketKey : String := "Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Гарантия возврата по поставке 1 и вознаграждение банка"

def inputs : List Input :=
  [hearing docketKey [0,3,1,4] 15 15 0,
   hearing docketKey [10,3,1,4] 15 15 0,
   hearing docketKey [4,3,1,4] 15 15 0,
   hearing docketKey [0,8,1,4] 15 15 0,
   hearing docketKey [0,3,0,4] 15 15 0,
   hearing docketKey [0,3,2,4] 15 15 0,
   hearing docketKey [0,3,1,8] 15 15 0,
   hearing docketKey [0,3,1,25] 15 15 0]

def actual (ev : Input) : Outcomes :=
  let advanceBack := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let basis := ev.history.2.getD 2 0
  let indexN := ev.history.2.getD 3 0
  let g := BookAutonomyCuts.refund
  let s := {BookAutonomyCuts.transaction with journal := [⟨.customer,1,10⟩], refunds := [⟨9,advanceBack⟩]}
  let charge : Security.Installments Nat Nat := ⟨102,0,2,1,fee,[⟨2,fee⟩],Nat.zero_add fee,[]⟩
  let r : RefundStatus := match basis with | 1 => .dueFrom 10 | 2 => .unresolved | _ => .notPresentlyPayable
  match positions g (BookAutonomyCuts.dataAt indexN) (BookAutonomyCuts.request g 20) s (fun _ => none) r charge 7 15 with
  | .error _ => []
  | .ok x =>
    let u := match x.onPrincipalForAdvance with
      | .ok (some ⟨0,1,.perform ⟨.money 7,n⟩⟩) => (0,n)
      | .ok none => (0,0)
      | .error .underlyingAssessment => (1,0)
      | _ => (99,0)
    let v := match x.onPrincipalForFees with
      | some ⟨0,2,.perform ⟨.money 7,n⟩⟩ => n
      | none => 0
      | _ => 99
    let w := match x.onGuarantor with
      | .ok (some ⟨2,1,.perform ⟨.money 7,n⟩⟩) => n
      | .ok none => 0
      | _ => 99
    one [u.1,u.2,v,w]

def separate (ev : Input) : Outcomes :=
  let advanceBack := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let basis := ev.history.2.getD 2 0
  let indexN := ev.history.2.getD 3 0
  one [bit (basis==2),bit (basis==1)*(10-advanceBack),fee,min 20 (25-indexN)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let advanceBack := ev.history.2.getD 0 0
  let fee := ev.history.2.getD 1 0
  let indexN := ev.history.2.getD 3 0
  match sheet with
  | [_,refundDue,fees,bank] =>
    refundDue+advanceBack≤10 && fees==fee && bank≤20 && bank+indexN≤25
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,10,3,20]],[[0,0,3,20]],[[0,6,3,20]],[[0,10,8,20]],[[0,0,3,20]],[[1,0,3,20]],[[0,10,3,17]],[[0,10,3,0]]] := by
  rw [trial.replay checked]
  rfl
end P124

namespace P125
/- 3.14/2 · 176:21 · Obligations.Audit.BookAutonomy.unrelated
Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Ссылка на договор и прямо названный комплект чертежей
Сарбаш о независимости от несогласованных условий. Технические документы здесь самостоятельное письменное условие.
Банк обязан фонду до 400. Срок чертежей 14, отсутствие передачи обозначено днём 0, на день 16 журнал заполнен до указанного дня. Обязателен только названный факт. Условия выдачи по другому договору представлены отдельно.
Поля фактов · named:условие о чертежах;arrived:день передачи;outside:иное условие;logDay:журнал чертежей до
Поля ведомости · status:1 взыскать 2 нет основания 3 нужны сведения;bank:к выплате
Посторонний факт не меняет 400. Опоздание по названному документу закрывает вызов, отсутствие записи при неполном журнале оставляет вопрос открытым.
Доступный текст гарантии и вызов уже установлены. Граница сведений относится здесь к журналу документов. -/
def docketKey : String := "Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Ссылка на договор и прямо названный комплект чертежей"

def inputs : List Input :=
  [hearing docketKey [1,14,0,16] 16 16 0,
   hearing docketKey [1,15,0,16] 16 16 0,
   hearing docketKey [1,14,1,16] 16 16 0,
   hearing docketKey [1,0,0,16] 16 16 0,
   hearing docketKey [1,0,0,13] 16 16 0,
   hearing docketKey [0,0,0,13] 16 16 0,
   hearing docketKey [0,15,0,16] 16 16 0]

def actual (ev : Input) : Outcomes :=
  let named := ev.history.2.getD 0 0
  let arrived := ev.history.2.getD 1 0
  let outside := ev.history.2.getD 2 0
  let logDay := ev.history.2.getD 3 0
  let g := {BookPromise.promise with relatedAgreements := ["другой"], requiredFacts := if on named then ["чертежи"] else []}
  let docs : DocumentsDue := ⟨14,if arrived==0 then .undelivered else .received arrived,some logDay⟩
  let c : Case String String := {sentOn := some 12, satisfies := fun _ day k => if k=="чертежи" then docs.timely day else some (on outside)}
  match g.claim c (BookPromise.call (.money "RUB")) ev.cut.day with
  | .ok (some ⟨"банк","фонд",.perform t⟩) => one [1,t.quantity]
  | .ok none => one [2,0]
  | .error .conditionEvidence => one [3,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let named := ev.history.2.getD 0 0
  let arrived := ev.history.2.getD 1 0
  let logDay := ev.history.2.getD 3 0
  if named==0 || (arrived>0 && arrived≤14) then one [1,400] else if arrived==0 && logDay<14 then one [3,0] else one [2,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let logDay := ev.history.2.getD 3 0
  match sheet with
  | [status,bank] =>
    bank==400*bit (status==1) && (status !=3 || logDay<14)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,400]],[[2,0]],[[1,400]],[[2,0]],[[3,0]],[[1,400]],[[1,400]]] := by
  rw [trial.replay checked]
  rfl
end P125

namespace P126
/- 3.14/3 · 178:21 · Obligations.Audit.BookAutonomy.permission
Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Банк приобрёл у принципала требование «а» к фонду
Сарбаш, барьер зачёта при уступке от принципала и его снятие. Применение к суммам связано с главами 4 и 6.
Уступлено 25. Банк должен по заявке 400 из 500, заявление сделано и доставлено в день 16. Отдельное соглашение действует с указанной даты, 0 означает отсутствие. Оговорка в гарантии имеет самостоятельную силу.
Поля фактов · direct:прямо разрешено;whenAgreed:первый день соглашения;rightParty:фонд;rightClaim:охват а
Поля ведомости · permission:есть разрешение;settled:зачтено;passive:банк фонду;active:фонд банку
Охват именно «а» к дате заявления даёт 375 и 0. При чужом лице, другом требовании и запоздалом соглашении остаются 400 и 25, если нет прямого разрешения.
Вход не содержит результата зачёта. Прочие препятствия, конвертация и повторные уступки не предполагаются. -/
def docketKey : String := "Сопоставляем обязанность принципала, обещание банка и самостоятельное разрешение на зачёт. Строки с разными договорами не суммируются · Банк приобрёл у принципала требование «а» к фонду"

def inputs : List Input :=
  [hearing docketKey [0,16,1,1] 18 18 0,
   hearing docketKey [0,17,1,1] 18 18 0,
   hearing docketKey [0,0,1,1] 18 18 0,
   hearing docketKey [0,16,0,1] 18 18 0,
   hearing docketKey [0,16,1,0] 18 18 0,
   hearing docketKey [1,0,1,1] 18 18 0,
   hearing docketKey [1,16,0,1] 18 18 0]

def actual (ev : Input) : Outcomes :=
  let direct := ev.history.2.getD 0 0
  let whenAgreed := ev.history.2.getD 1 0
  let rightParty := ev.history.2.getD 2 0
  let rightClaim := ev.history.2.getD 3 0
  let scope : AssignedSetoff String := if on direct then .specified ["а"] else .prohibited
  let g := BookAutonomy.bank scope
  let a : Permission String String := ⟨"г","банк",if on rightParty then "фонд" else "другой",whenAgreed,.specified [if on rightClaim then "а" else "б"]⟩
  let z := {(BookAutonomy.line scope "а" 16).z with agreement := if whenAgreed>0 then some a else none}
  match z.accounts g {sentOn := some 12} (BookPromise.call (.money "RUB")) 18 with
  | .ok out =>
    let x := match out.onGuarantor with
      | some ⟨"банк","фонд",.perform t⟩ => t.quantity
      | _ => 999
    let y := match out.onBeneficiary with
      | some ⟨"фонд","банк",.perform t⟩ => t.quantity
      | none => 0
      | _ => 999
    if y==out.activeBalance then one [bit (z.permissionFrom g 12 16).isSome,out.settlement.amount,x,y] else []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let direct := ev.history.2.getD 0 0
  let whenAgreed := ev.history.2.getD 1 0
  let rightParty := ev.history.2.getD 2 0
  let rightClaim := ev.history.2.getD 3 0
  let ok := bit (direct==1 || (whenAgreed>0 && whenAgreed≤16 && rightParty*rightClaim==1))
  one [ok,25*ok,400-25*ok,25*(1-ok)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [permission,settled,passive,active] =>
    passive+settled==400 && active+settled==25 && settled≤25*permission
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,25,375,0]],[[0,0,400,25]],[[0,0,400,25]],[[0,0,400,25]],[[0,0,400,25]],[[1,25,375,0]],[[1,25,375,0]]] := by
  rw [trial.replay checked]
  rfl
end P126

end Obligations.Audit.Trial272.Autonomy
