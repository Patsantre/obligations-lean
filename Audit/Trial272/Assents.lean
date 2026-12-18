import Audit.Trial272.Kernel
import Audit.BookAssentRule
import Audit.BookAssentTests
import Audit.BookPointClaimsTitle
import Audit.CessionAdmissionConsistency

namespace Obligations.Audit.Trial272.Assents
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer
def codeFinding (x : Finding) := match x with
  | .passed => 1
  | .challengeable .statutoryApproval => 2
  | .challengeable .former382 => 3
  | .challengeable .nonmoney388 => 4
  | .challengeable .abuse => 5
  | .annulled _ => 6
  | _ => 9
def assessCase (c : Admission.Case Nat Nat Nat) : Record :=
  match c.review ⟨8,0⟩,BookAssent.read c with
  | .ok r,.ok (_,b,v,p) => [r.missingAtTransfer.length,r.missingAtReview.length,bit b,codeFinding v,p]
  | .error .identityEvidence,_ => [0,0,0,0,0]
  | _,_ => []

namespace P178
/- 4.7/2 · 225:5 · Obligations.Audit.BookPointClaims.identity
Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Достаточно ли фразы о значении личности
Сарбаш о существенном значении личности. Неподтверждённая декларация квалифицируется отдельно.
Денежное право. Профиль 1 объективно существенно, 2 декларация, 3 не выяснено, 0 обычное. Известность отсутствия согласия приобретателю установлена отдельно. День согласия 0 означает его отсутствие.
Поля фактов · identity:профиль;dayN:согласие должника;knows:знал
Поля ведомости · missing:не хватало в 5;still:не хватает в 8;broken:нарушение;status:результат;holder:держатель
Существенность добавляет голос должника. Декларация сама по себе оставляет договорное нарушение. Позднее согласие не переписывает историю, но меняет текущий риск.
Результат 0 означает нехватку доказательств личности. Даже оспоримость до аннулирования сохраняет титул. -/
def docketKey : String := "Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Достаточно ли фразы о значении личности"

def inputs : List Input :=
  [hearing docketKey [1,0,1] 7 8 0,
   hearing docketKey [2,0,1] 7 8 0,
   hearing docketKey [3,0,1] 7 8 0,
   hearing docketKey [0,0,1] 7 8 0,
   hearing docketKey [1,5,1] 7 8 0,
   hearing docketKey [1,6,1] 7 8 0,
   hearing docketKey [1,0,0] 7 8 0,
   hearing docketKey [2,5,1] 7 8 0]

def actual (ev : Input) : Outcomes :=
  let identity := ev.history.2.getD 0 0
  let dayN := ev.history.2.getD 1 0
  let knows := ev.history.2.getD 2 0
  let i : Admission.Identity := match identity with | 1 => .essential | 2 => .declaredOnly | 3 => .unresolved | _ => .ordinary
  let f := BookAssent.deal true false .book2016
  let yes : Admission.Assent Nat Nat := ⟨5,f.proposal.move,2,⟨dayN,0⟩,false⟩
  one (assessCase {ledger := f,identity := i, assents := if dayN>0 then [yes] else [],knewMissingFor := if on knows then [2] else []})

def separate (ev : Input) : Outcomes :=
  let identity := ev.history.2.getD 0 0
  let dayN := ev.history.2.getD 1 0
  let knows := ev.history.2.getD 2 0
  let need := bit (identity==1)
  let gap := bit (dayN==0 || dayN>5)
  let now := bit (dayN==0)*need
  if identity==3 then one [0,0,0,0,0] else one [need*gap,now,bit (identity==2)*gap,1+knows*now,6]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [missing,still,_,status,holder] =>
    still≤missing && (status==0 || holder==6) && (status !=2 || still==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0,2,6]],[[0,0,1,1,6]],[[0,0,0,0,0]],[[0,0,0,1,6]],[[0,0,0,1,6]],[[1,0,0,1,6]],[[1,1,0,1,6]],[[0,0,0,1,6]]] := by
  rw [trial.replay checked]
  rfl
end P178

namespace P179
/- 4.7/3 · 225:32 · Obligations.Audit.CessionAdmissionConsistency.monetary_title
Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Запрет денежной уступки, знание и совместная цель причинить вред
Сарбаш о действии денежной уступки. Совместный умысел и судебный исход проверены в отдельных ветвях исходной модели.
Прямой договорный запрет. Недействительность вследствие злоупотребления проверяется только в случае решения по тому же основанию. Согласие дано к сделке либо отсутствует.
Поля фактов · knownN:знание;harm:общая цель;judged:суд аннулировал;yes:согласие
Поля ведомости · broken:нарушен запрет;status:результат;holder:держатель;newSum:может требовать 6
Обычное знание сохраняет переход. При совместном умысле возникает оспоримость. Решение об аннулировании снимает именно 100 у 6.
По сравнению с 4.1/2 отдельно исследована недобросовестность. Само по себе знание и судебная оценка не отождествлены. -/
def docketKey : String := "Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Запрет денежной уступки, знание и совместная цель причинить вред"

def inputs : List Input :=
  [hearing docketKey [1,0,0,0] 7 8 0,
   hearing docketKey [0,0,0,0] 7 8 0,
   hearing docketKey [1,1,0,0] 7 8 0,
   hearing docketKey [1,1,1,0] 7 8 0,
   hearing docketKey [1,0,0,1] 7 8 0,
   hearing docketKey [0,0,0,1] 7 8 0]

def actual (ev : Input) : Outcomes :=
  let knownN := ev.history.2.getD 0 0
  let harm := ev.history.2.getD 1 0
  let judged := ev.history.2.getD 2 0
  let yes := ev.history.2.getD 3 0
  let f := BookAssent.deal true (on knownN) .book2016
  let p := {f.proposal with jointIntentToHarm := on harm,annulledOnDebtorSuit := on judged,consent := if on yes then some ⟨5,2,6,⟨5,0⟩⟩ else none}
  let c : Admission.Case Nat Nat Nat := {ledger := {f with proposal := p},covenant := .prohibition}
  match c.review ⟨8,0⟩,c.fileThrough ⟨7,0⟩ ⟨8,0⟩ with
  | .ok r,.ok x =>
    match x.atTime ⟨7,0⟩ with
    | .ok z => one [bit r.covenantBroken,codeFinding z.finding,z.holder,if z.holder==6 then z.holderBalance else 0]
    | _ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let harm := ev.history.2.getD 1 0
  let judged := ev.history.2.getD 2 0
  let yes := ev.history.2.getD 3 0
  one [1-yes,if on judged then 6 else if on harm then 5 else 1,6-3*judged,100*(1-judged)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [_,status,holder,newSum] =>
    newSum==100*bit (holder==6) && (status !=6 || newSum==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,6,100]],[[1,1,6,100]],[[1,5,6,100]],[[1,6,3,0]],[[0,1,6,100]],[[0,1,6,100]]] := by
  rw [trial.replay checked]
  rfl
end P179

namespace P180
/- 4.7/4 · 226:42 · Obligations.Audit.BookAssent.rule
Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Не перечислен полный аванс расходов должнику
Сарбаш, сопоставление денежного и иного требования. Для неденежного отдельный профиль sinceJune2018.
Стороны предусмотрели аванс 20. Старый и новый кредиторы перечисляют свои части. Знание приобретателя о нарушении установлено отдельно. Решения суда нет.
Поля фактов · cash:денежное;knows:знает;old:от 3;buyer:от 6;mode:поздняя редакция;extraDay:день дополнительного платежа 5 от нового или 0
Поля ведомости · left:не доплачено;breach:нарушение;status:заключение;party:кредитор
Недоплата 5 нарушает условие в обоих случаях. Риск оспаривания за нарушение здесь возникает при неденежном требовании и знании, основание зависит от редакции. Доплата нового кредитора в день 4 закрывает недостачу. При поступлении в момент перехода 5 или после него условие об авансе уже нарушено.
Предварительное финансирование согласовано, всеобщая обязанность авансировать расходы не предполагается. -/
def docketKey : String := "Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Не перечислен полный аванс расходов должнику"

def inputs : List Input :=
  [hearing docketKey [0,1,10,5,0] 7 8 0,
   hearing docketKey [1,1,10,5,0] 7 8 0,
   hearing docketKey [0,0,10,5,0] 7 8 0,
   hearing docketKey [0,1,10,10,0] 7 8 0,
   hearing docketKey [0,1,20,5,0] 7 8 0,
   hearing docketKey [0,1,10,5,0] 7 8 1,
   hearing docketKey [1,1,10,5,0] 7 8 1,
   hearing docketKey [0,1,10,5,4] 7 8 0,
   hearing docketKey [0,1,10,5,5] 7 8 0,
   hearing docketKey [0,1,10,5,6] 7 8 0,
   hearing docketKey [1,1,10,5,4] 7 8 0,
   hearing docketKey [0,1,10,5,4] 7 8 1]

def actual (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let knows := ev.history.2.getD 1 0
  let old := ev.history.2.getD 2 0
  let buyer := ev.history.2.getD 3 0
  let extraDay := ev.history.2.getD 4 0
  let mode := ev.reading
  let ed : Edition := if on mode then .sinceJune2018 else .book2016
  let basis := BookAssent.exampleCase (on cash) (on knows) ed 20 old buyer
  let charges := basis.costs.map fun z => {z with entries := if extraDay==0 then [] else [⟨5,81,⟨extraDay,0⟩,.reimbursed 6 2 4 5⟩]}
  let c := {basis with costs := charges}
  match BookAssent.read c with
  | .ok (n,b,x,h) => one [n,bit b,codeFinding x,h]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let knows := ev.history.2.getD 1 0
  let old := ev.history.2.getD 2 0
  let buyer := ev.history.2.getD 3 0
  let extraDay := ev.history.2.getD 4 0
  let mode := ev.reading
  let credit := 5 * bit (0<extraDay && extraDay<5)
  let b := bit (old+buyer+credit<20)
  one [20-(old+buyer+credit),b,1+(2+mode)*b*(1-cash)*knows,6]

def balance (ev : Input) (sheet : Record) : Bool :=
  let old := ev.history.2.getD 2 0
  let buyer := ev.history.2.getD 3 0
  let extraDay := ev.history.2.getD 4 0
  match sheet with
  | [left,breach,_,party] =>
    left+min 20 (old+buyer+5*bit (extraDay>0 && extraDay<5))==20 && breach==bit (left>0) && party==6
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[5,1,3,6]],[[5,1,1,6]],[[5,1,1,6]],[[0,0,1,6]],[[0,0,1,6]],[[5,1,4,6]],[[5,1,1,6]],[[0,0,1,6]],[[5,1,3,6]],[[5,1,3,6]],[[0,0,1,6]],[[0,0,1,6]]] := by
  rw [trial.replay checked]
  rfl
end P180

namespace P181
/- 4.7/5 · 228:4 · Obligations.Audit.BookAssent.two
Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Отсутствующие голоса солидарных кредиторов 7 и 8
Сарбаш о согласии иных солидарных кредиторов и возможности отступления по соглашению.
Кредиторы 3, 7, 8. При особом соглашении достаточно 7. Подтверждение 7 датировано отдельно, 8 вносит голос в 5 или не вносит. Отсутствие согласия известно 6.
Поля фактов · waiver:достаточно 7;when7:день голоса 7;yes8:одобрил 8
Поля ведомости · before7:не было 7;before8:не было 8;after7:нет 7 сейчас;after8:нет 8 сейчас;status:решение;holder:титул
В день 5 не хватает обоих голосов. В день 8 остаётся вопрос о 8. Соглашение меняет круг голосующих. Дата реально поступившего согласия 7 сохраняется.
Отсутствие голосов отслеживается персонально. Вопросы суда и состава иной группы отдельно не разрешаются. -/
def docketKey : String := "Долг 1 лица 2 перед 3 на 100 единиц 4 уступается 6 в день 5. Проверка титула на день 7 по сведениям дня 8. Результат 0 открыто, 1 перешло, 2 оспоримо по согласию, 3 или 4 оспоримо по редакции, 5 злоупотребление, 6 аннулировано · Отсутствующие голоса солидарных кредиторов 7 и 8"

def inputs : List Input :=
  [hearing docketKey [0,6,0] 7 8 0,
   hearing docketKey [1,6,0] 7 8 0,
   hearing docketKey [0,5,0] 7 8 0,
   hearing docketKey [0,6,1] 7 8 0,
   hearing docketKey [0,9,1] 7 8 0,
   hearing docketKey [0,9,0] 7 8 0,
   hearing docketKey [1,5,0] 7 8 0]

def actual (ev : Input) : Outcomes :=
  let waiver := ev.history.2.getD 0 0
  let when7 := ev.history.2.getD 1 0
  let yes8 := ev.history.2.getD 2 0
  let c := BookAssent.voters (on waiver) when7
  let e : Admission.Assent Nat Nat := ⟨5,c.ledger.proposal.move,8,⟨5,0⟩,false⟩
  let x := {c with assents := c.assents ++ (if on yes8 then [e] else [])}
  match x.review ⟨8,0⟩,BookAssent.read x with
  | .ok r,.ok (_,_,v,h) =>
    one [bit (r.missingAtTransfer.contains 7),bit (r.missingAtTransfer.contains 8),bit (r.missingAtReview.contains 7),bit (r.missingAtReview.contains 8),codeFinding v,h]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let waiver := ev.history.2.getD 0 0
  let when7 := ev.history.2.getD 1 0
  let yes8 := ev.history.2.getD 2 0
  let b := (1-waiver)*(1-yes8)
  one [bit (when7>5),b,bit (when7>8),b,1+bit (b>0 || when7>8),6]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [before7,before8,after7,after8,status,_] =>
    after7≤before7 && after8≤before8 && (status==2)==(after7+after8>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0,1,2,6]],[[1,0,0,0,1,6]],[[0,1,0,1,2,6]],[[1,0,0,0,1,6]],[[1,0,1,0,2,6]],[[1,1,1,1,2,6]],[[0,0,0,0,1,6]]] := by
  rw [trial.replay checked]
  rfl
end P181

end Obligations.Audit.Trial272.Assents
