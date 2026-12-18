import Audit.Trial272.Kernel
import Audit.BookRecordingExact
import Audit.BookRecordingTests

namespace Obligations.Audit.Trial272.Formal
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer ClaimTransfer.Formality
def levelCode (l : Level) := match l with | .oral => 0 | .written => 1 | .notarial => 2
def lv (n : Nat) : Level := if n==0 then .oral else if n==1 then .written else .notarial
def sale := BookAssent.deal true false .book2016

namespace P184
/- 4.9/1 · 230:27 · Obligations.Audit.BookRecording.combined
Цедент 3 и приобретатель 6 заключают сделку 5 о требовании 1 из договора 7. В деле на 100 единиц применяется обычный режим публичности. Должник 2 · Форма исходной сделки, минимум закона и соглашение о заключении
Сарбаш о форме уступки. Совокупный минимум и механизм доказательств взяты из Formality.
Уровни 0 устно, 1 письменно, 2 нотариально. Документ оформлен в день 5, поступил в доказательства в 6. Реально использованный способ установлен в 7, решения суда нет.
Поля фактов · sourceN:исходная;legal:самостоятельный минимум;terms:согласовано;actualN:фактически;seen:известно по
Поля ведомости · required:минимум;observed:установлено;status:1 годна 2 недействительна 3 не заключена 4 мало доказательств;party:держатель 0 открыто
Требуется строгий из трёх уровней. До выяснения использованного способа нет достаточных данных об отсутствии нотариального оформления. После выяснения возможна недействительность.
Статусы рассчитаны при отсутствии судебного восполнения и иных доказательств. Нули поля держателя при неопределённости служебные. -/
def docketKey : String := "Цедент 3 и приобретатель 6 заключают сделку 5 о требовании 1 из договора 7. В деле на 100 единиц применяется обычный режим публичности. Должник 2 · Форма исходной сделки, минимум закона и соглашение о заключении"

def inputs : List Input :=
  [hearing docketKey [1,2,0,1] 5 8 0,
   hearing docketKey [1,1,0,1] 5 8 0,
   hearing docketKey [1,2,0,2] 5 8 0,
   hearing docketKey [1,2,0,1] 5 6 0,
   hearing docketKey [1,1,0,1] 5 5 0,
   hearing docketKey [1,1,1,1] 5 8 0,
   hearing docketKey [1,1,1,0] 5 8 0,
   hearing docketKey [2,1,0,1] 5 8 0,
   hearing docketKey [1,1,2,1] 5 8 0]

def actual (ev : Input) : Outcomes :=
  let sourceN := ev.history.2.getD 0 0
  let legal := ev.history.2.getD 1 0
  let terms := ev.history.2.getD 2 0
  let actualN := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let m : Formality.Medium := if actualN==2 then .notarized true true else if actualN==1 then .paper true else .oral
  let f := {BookRecording.facts .registered 8 8 with originalForm := some (lv sourceN),independentMinimum := lv legal,agreedForConclusion := lv terms,formSettledOn := some ⟨7,0⟩,instruments := [⟨BookRecording.ref,⟨5,0⟩,⟨6,0⟩,m⟩]}
  let u : Surety.Moment := ⟨seen,0⟩
  match f.review 7 sale.proposal u with
  | .ok r =>
    let v := match r.status with | .compliant => 1 | .invalid => 2 | .notConcluded => 3 | .evidenceMissing => 4 | _ => 9
    let party := match f.fileThrough 7 sale ⟨5,0⟩ u with
      | .ok x => ((x.atTime ⟨5,0⟩).toOption.map Account.holder).getD 99
      | .error .formEvidence => 0
      | _ => 99
    one [levelCode r.minimum,levelCode r.observed,v,party]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let sourceN := ev.history.2.getD 0 0
  let legal := ev.history.2.getD 1 0
  let terms := ev.history.2.getD 2 0
  let actualN := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let observed := if seen<6 then 0 else actualN
  let k := max sourceN (max legal terms)
  let status := if observed≥k then 1 else if seen<7 then 4 else if k==2 then 2 else if observed<terms then 3 else 4
  one [k,observed,status,if status==4 then 0 else if status==1 then 6 else 3]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [required,observed,status,party] =>
    (status==1)==(observed≥required) && (status==4)==(party==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,1,2,3]],[[1,1,1,6]],[[2,2,1,6]],[[2,1,4,0]],[[1,0,4,0]],[[1,1,1,6]],[[1,0,3,3]],[[2,1,2,3]],[[2,1,2,3]]] := by
  rw [trial.replay checked]
  rfl
end P184

namespace P185
/- 4.9/2 · 231:8 · Obligations.Audit.BookRecording.registered
Цедент 3 и приобретатель 6 заключают сделку 5 о требовании 1 из договора 7. В деле на 100 единиц применяется обычный режим публичности. Должник 2 · Запись в реестре и приобретатель 9
Сарбаш о регистрации. Обычная публичность и знание третьего лица анализируются независимо от внутреннего титула.
Надлежащий договор на бумаге. Требуется реестр 8. Вид 1 регистрация, 2 заявление, 3 судебное предписание. Знание 0 нет и не должен, 1 знал, 2 не выяснено.
Поля фактов · kindN:вид записи;registry:реестр;dateN:день записи;bought:покупка третьего;knows:знание
Поля ведомости · party:между сторонами;status:1 зарегистрировано 2 защищён 3 осведомлён 4 знания не хватает 5 хронология;publicN:противопоставимо
Внутренний держатель 6 не меняется. Запись на дату приобретения действует для третьего лица. При одном заявлении роль играет знание 9.
Коды 4 и 5 не разрешают спор о публичности, в одном случае нет доказательства, во втором неверна дата. Приоритет нескольких приобретателей не выводится. -/
def docketKey : String := "Цедент 3 и приобретатель 6 заключают сделку 5 о требовании 1 из договора 7. В деле на 100 единиц применяется обычный режим публичности. Должник 2 · Запись в реестре и приобретатель 9"

def inputs : List Input :=
  [hearing docketKey [1,8,8,8,0] 10 10 0,
   hearing docketKey [1,8,8,7,0] 10 10 0,
   hearing docketKey [1,9,8,8,0] 10 10 0,
   hearing docketKey [2,8,8,8,0] 10 10 0,
   hearing docketKey [3,8,8,8,0] 10 10 0,
   hearing docketKey [2,8,8,8,1] 10 10 0,
   hearing docketKey [3,8,8,8,2] 10 10 0,
   hearing docketKey [1,8,4,8,0] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let registry := ev.history.2.getD 1 0
  let dateN := ev.history.2.getD 2 0
  let bought := ev.history.2.getD 3 0
  let knows := ev.history.2.getD 4 0
  let k : EntryKind := match kindN with | 1 => .registered | 2 => .application | _ => .orderToRegister
  let f := BookRecording.facts k dateN registry
  let q : Formality.Knowledge := match knows with | 0 => .neitherKnewNorShouldKnow | 1 => .knewOrShouldKnow | _ => .unresolved
  let e := f.effectOn sale ⟨9,7,1,⟨bought,0⟩,q⟩ ⟨10,0⟩
  let why := match e with
    | .ok .registered => 1
    | .ok .protectedThirdParty => 2
    | .ok .informedThirdParty => 3
    | .ok .knowledgeEvidence => 4
    | .error .chronology => 5
    | _ => 9
  match f.fileThrough 7 sale ⟨bought,0⟩ ⟨10,0⟩ with
  | .ok x => one [((x.atTime ⟨bought,0⟩).toOption.map Account.holder).getD 99,why,bit (why==1 || why==3)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let kindN := ev.history.2.getD 0 0
  let registry := ev.history.2.getD 1 0
  let dateN := ev.history.2.getD 2 0
  let bought := ev.history.2.getD 3 0
  let knows := ev.history.2.getD 4 0
  let registered := kindN==1 && registry==8 && dateN≤bought
  let k := if registered then (if dateN<5 then 5 else 1) else 2+knows
  one [6,k,bit (k==1 || k==3)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [party,status,publicN] =>
    party==6 && (publicN==0 || status==1 || status==3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[6,1,1]],[[6,2,0]],[[6,2,0]],[[6,2,0]],[[6,2,0]],[[6,3,1]],[[6,4,0]],[[6,5,0]]] := by
  rw [trial.replay checked]
  rfl
end P185

end Obligations.Audit.Trial272.Formal
