import Audit.Trial272.Kernel
import Audit.BookEdictTests
import Audit.BookPointLossEnd
import Obligations.PublicAct
import Obligations.PublicActExamples

namespace Obligations.Audit.Trial272.ExportBan
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Discharge PublicAct
open ClaimTransfer.Statutory (Evidence)
def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
def goods : Key String := ⟨"экспорт","отгрузка","поставщик","покупатель"⟩
def duty (paid : List Delay.Entry) : Duty String String :=
  let ref := Damages.Ref.mk goods.contract goods.duty "просрочка" goods.debtor goods.creditor (t 9)
  ⟨{schedule := ⟨ref,t 1,10,[⟨t 9,10⟩],paid,t 40⟩},true⟩
def b : Book String String := {duties := [duty [⟨t 8,2⟩,⟨t 12,3⟩,⟨t 17,2⟩]]}
def embargo : Ban String := {
  id := "ограничение вывоза",issuer := ⟨.state,"орган экспортного контроля","Российская Федерация"⟩,
  target := goods,extent := .part ⟨2,6⟩,issued := t 7,starts := t 10,binding := yes,
  prevents := yes,legalAlternative := no,causedByDebtorWrong := no,
  lift := some ⟨.invalidated,t 15,yes⟩,agreementExcludesRevival := no,natureExcludesRevival := no}
def amounts (acts : List (Ban String)) (day : Nat) (base := b) := do
  let r ← project base acts (t day) (t 30)
  let legal ← r.legal.remaining goods r.cut r.asOf
  let available ← r.performance.remaining goods r.cut r.asOf
  return (legal,available,r.assessments.lookup embargo.id)

def proofAt (v : Nat) (d := 1) : Evidence := if v==2 then .pending else .decided (on v) (t d)

namespace P267
/- 6.11/1 · 329:39 · Obligations.PublicAct.legal_alternative
Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Допустимый способ доставки вне запрета
Сарбаш о возможности законного исполнения.
Законная альтернатива проверена для всей запрещённой части. Оцениваются и сама обязанность, и возможность поставки.
Поля фактов · via:законный путь;required:акт обязателен;obstruct:препятствует;cut:день
Поля ведомости · noChange:акт не затронул;debt:остаток долга;realN:доступно к отгрузке
Доступный путь сохраняет 5 единиц на 12-е. При обязательном и препятствующем акте без альтернативы остаётся одна. До вступления в силу остаток 8.
Две записи об одном акте обработаны однократно. Расходы на смену способа поставки не рассчитаны. -/
def docketKey : String := "Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Допустимый способ доставки вне запрета"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 12 30 0,
   hearing docketKey [0,1,1] 12 30 0,
   hearing docketKey [0,0,1] 12 30 0,
   hearing docketKey [0,1,0] 12 30 0,
   hearing docketKey [0,1,1] 9 30 0,
   hearing docketKey [0,1,1] 10 30 0,
   hearing docketKey [1,1,1] 10 30 0]

def actual (ev : Input) : Outcomes :=
  let via := ev.history.2.getD 0 0
  let required := ev.history.2.getD 1 0
  let obstruct := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let law := {embargo with legalAlternative := proofAt via,binding := proofAt required,prevents := proofAt obstruct}
  match amounts [law,law] cut with
  | .ok (d,x,some k) => one [bit (k == .unaffected),d,x]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let via := ev.history.2.getD 0 0
  let required := ev.history.2.getD 1 0
  let obstruct := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let affected := bit (cut>=10)*required*obstruct*(1-via)
  let rest := 10-2-3*bit (cut>=12)-4*affected
  one [1-affected,rest,rest]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cut := ev.cut.day
  match sheet with
  | [noChange,debt,realN] =>
    debt==realN && debt+2+3*bit (cut>=12)+4*(1-noChange)==10
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,5,5]],[[0,1,1]],[[1,5,5]],[[1,5,5]],[[1,8,8]],[[0,4,4]],[[1,8,8]]] := by
  rw [trial.replay checked]
  rfl

theorem alternative (u : Ban String) (day : Nat) (clock : (t 30).before (t day) = false)
    (order : u.starts.before u.issued = false) (alt : u.legalAlternative.atTime (t 30) = some true) :
    u.assess b (t day) (t 30) = .ok ⟨.unaffected,none,none⟩ :=
  legal_alternative u b _ _ clock order alt
end P267

namespace P268
/- 6.11/2 · 331:9 · Obligations.Audit.BookPointLoss.retained
Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Правонарушение поставщика, вызвавшее запрет
Сарбаш о сохранении долга. Дата получения доказательств задаётся отдельно.
Причина запрета выясняется 14-го. Одинаковые отгрузки и запрет без законной альтернативы, срез на 12-е. Два продолжения при недостатке знаний.
Поля фактов · wrongN:установлено нарушение;seen:граница сведений
Поля ведомости · openN:требуется факт;retained:сохранение;debt:юридический остаток;realN:доступно
Одну единицу можно передать в любом случае. Доказанная неправомерность сохраняет ещё четыре в составе долга. До 14-го варианты неразличимы по доступным сведениям.
При нехватке данных расчёт дополнен обоими ответами на вопрос о нарушении. Проверка не устанавливает основания для взыскания убытков. -/
def docketKey : String := "Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Правонарушение поставщика, вызвавшее запрет"

def inputs : List Input :=
  [hearing docketKey [1] 12 14 0,
   hearing docketKey [0] 12 14 0,
   hearing docketKey [0] 12 13 0,
   hearing docketKey [1] 12 13 0,
   hearing docketKey [1] 12 30 0,
   hearing docketKey [0] 12 30 0]

def actual (ev : Input) : Outcomes :=
  let wrongN := ev.history.2.getD 0 0
  let seen := ev.knownThrough.day
  let check := fun n d => do
    let law := {embargo with causedByDebtorWrong := proofAt n d}
    let r ← project b [law] (t 12) (t seen)
    let x ← r.legal.remaining goods r.cut r.asOf
    let y ← r.performance.remaining goods r.cut r.asOf
    return [bit (r.assessments.lookup law.id == some PublicAct.Status.retainedForWrongdoing),x,y]
  let causeN := wrongN
  match check causeN 14 with
  | .ok row => one (0::row)
  | .error (.factNeeded _) =>
    match check 0 seen,check 1 seen with
    | .ok a,.ok c => [1::a,1::c]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let wrongN := ev.history.2.getD 0 0
  let seen := ev.knownThrough.day
  let x := 10-2-3
  let y := x-4
  if seen<14 then [[1,0,y,y],[1,1,x,y]] else one [0,wrongN,y+wrongN*4,y]

def balance (ev : Input) (sheet : Record) : Bool :=
  let seen := ev.knownThrough.day
  match sheet with
  | [openN,retained,debt,realN] =>
    debt==realN+4*retained && realN+4+2+3==10 && openN==bit (seen<14)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,5,1]],[[0,0,1,1]],[[1,0,1,1],[1,1,5,1]],[[1,0,1,1],[1,1,5,1]],[[0,1,5,1]],[[0,0,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P268

namespace P269
/- 6.11/3 · 332:4 · Obligations.Audit.BookEdict.lifted
Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Отмена запрета и судьба непрекратившегося долга
Сарбаш о последствиях отмены акта. Договорное исключение показано в пределах конкретной модели.
Отказа кредитора нет. Когда причина запрета в поведении должника, долг сохранялся. Проверяется отличие от восстановления прекратившегося долга.
Поля фактов · wrongN:нарушение;excludes:договор исключает возобновление или 2 неизвестно;lift:отмена состоялась;cut:день
Поля ведомости · flagN:1 снят запрет 2 восстановлен 3 исключено 4 сохранён 5 прекращён;debt:долг;realN:к отгрузке
После снятия запрета доступны все 5 по изначально сохранившемуся долгу, даже без данных об исключении возобновления. Для прекращённого долга оговорка меняет 5 на 1.
Равные остатки при снятии запрета и восстановлении сопровождаются разными основаниями. Поздняя отгрузка 17-го вне среза. -/
def docketKey : String := "Поставка 10 единиц с отгрузками 2 и 3 в дни 8 и 12. Акт издан 7-го, охватывает единицы 3–6 с 10-го, отмена с 15-го · Отмена запрета и судьба непрекратившегося долга"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 15 30 0,
   hearing docketKey [1,1,1] 14 30 0,
   hearing docketKey [1,1,0] 15 30 0,
   hearing docketKey [1,0,1] 15 30 0,
   hearing docketKey [1,2,1] 15 30 0,
   hearing docketKey [0,1,1] 15 30 0,
   hearing docketKey [0,0,1] 15 30 0,
   hearing docketKey [0,0,0] 15 30 0,
   hearing docketKey [0,0,1] 14 30 0]

def actual (ev : Input) : Outcomes :=
  let wrongN := ev.history.2.getD 0 0
  let excludes := ev.history.2.getD 1 0
  let lift := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let actN := {embargo with causedByDebtorWrong := proofAt wrongN,agreementExcludesRevival := proofAt excludes,lift := some ⟨.invalidated,t 15,proofAt lift 15⟩}
  match amounts [actN] cut with
  | .ok (x,y,some k) =>
    let z := match k with
      | .prohibitionLifted => 1
      | .restored => 2
      | .excludedByTermsOrNature => 3
      | .retainedForWrongdoing => 4
      | .extinguished => 5
      | _ => 0
    one [z,x,y]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let wrongN := ev.history.2.getD 0 0
  let excludes := ev.history.2.getD 1 0
  let lift := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let lifted := lift==1 && cut>=15
  if wrongN==1 then one [if lifted then 1 else 4,5,if lifted then 5 else 1] else
  if !lifted then one [5,1,1] else if excludes==1 then one [3,1,1] else one [2,5,5]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [flagN,debt,realN] =>
    debt<=5 && realN<=debt && debt-realN==4*bit (flagN==4) && (flagN==1 || flagN==2)==(realN==5)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,5,5]],[[4,5,1]],[[4,5,1]],[[1,5,5]],[[1,5,5]],[[3,1,1]],[[2,5,5]],[[5,1,1]],[[5,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P269

end Obligations.Audit.Trial272.ExportBan
