import Obligations.Responsibility
import Obligations.DefectiveDelivery

/-! Сарбаш, гл. 5, §§ 11–12, с. 291–292. Внешняя ответственность
перед кредитором за действия конкретного исполнителя. -/
namespace Obligations.PerformanceActors
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open ThirdPartyPayment (Circumstance)
variable {Key Party Act : Type}

inductive Role where
  | employee
  /-- Установленный факт возложения и доступность этого факта для кредитора. -/
  | thirdParty (entrustment : Circumstance)
  deriving DecidableEq

structure Service (Key Party : Type) where
  contract : Key
  duty : Key
  debtor : Party
  performer : Party
  role : Role
  starts : Moment
  ends : Option Moment := none
  /-- Установлено основание роли, включая отсутствие поручения для инициативного исполнения. -/
  established : Evidence
  deriving DecidableEq

structure DirectRule (Key Party : Type) where
  provision : Key
  ref : Ref Key Party
  performer : Party
  /-- Именно закон возлагает внешнюю ответственность на этого непосредственного исполнителя. -/
  applies : Evidence
  deriving DecidableEq

structure Conduct (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  performer : Party
  when : Moment
  service : Service Key Party
  inPerformance : Evidence
  causedBreach : Evidence
  /-- Специальный случай п. 6 ст. 313, недостатки фактически предоставленного
  неденежного исполнения. Простое бездействие постороннего лица сюда не входит. -/
  defectiveNonmoneyProvided : Evidence := .pending
  directRule : Option (DirectRule Key Party) := none
  deriving DecidableEq

inductive Ground (Key : Type) where
  | employee | entrusted | directByLaw (provision : Key) | voluntaryDefect
  deriving DecidableEq

structure Attribution (Key Party : Type) where
  claim : Ref Key Party
  ground : Ground Key
  deriving DecidableEq

def Conduct.resolve [DecidableEq Key] [DecidableEq Party] (x : Conduct Key Party) (cut asOf : Moment) :
    Except (Issue Key) (Option (Attribution Key Party)) := do
  let r := x.ref
  let s := x.service
  if asOf.before cut || r.occurred.before x.when || s.ends.any (·.before s.starts) then throw .chronology
  if cut.before r.occurred then return none
  if x.performer == r.debtor || x.performer == r.creditor then throw .scope
  if s.contract != r.contract || s.duty != r.duty || s.debtor != r.debtor || s.performer != x.performer ||
      x.when.before s.starts || s.ends.any (fun last => !x.when.before last) then return none
  let findings := [s.established.atTime asOf,x.inPerformance.atTime asOf,x.causedBreach.atTime asOf]
  if findings.contains (some false) then return none
  if findings.contains none then throw (.factNeeded x.id)
  match s.role with
  | .employee => return some ⟨r,.employee⟩
  | .thirdParty entrustment =>
    let mut direct := false
    let mut ground := Ground.entrusted
    if entrustment == .absent then
      let some defect := x.defectiveNonmoneyProvided.atTime asOf | throw (.factNeeded x.id)
      if !defect then return none
      ground := .voluntaryDefect
    else if let some law := x.directRule then
      if law.ref != r || law.performer != x.performer then throw .scope
      let some applies := law.applies.atTime asOf | throw (.factNeeded law.provision)
      if applies then
        direct := true
        ground := .directByLaw law.provision
    let debtor := DefectiveDelivery.respondent r.debtor x.performer entrustment direct
    return some ⟨{r with debtor},ground⟩

/-- Несколько работников могут причинить одну потерю. Взыскание с одного
ответчика за один эпизод рассчитывается один раз по общим статьям и платежам.
Самостоятельное нарушение другого лица рассматривается отдельным эпизодом. -/
def awardAgainst [DecidableEq Key] [DecidableEq Party] (original : Ref Key Party)
    (acts : List (Conduct Key Party)) (caseFile : Responsibility.Case Key Party)
    (loss : File Key Party) (cut asOf : Moment) (pay : Key → Nat → Act) :
    Except (Issue Key) (Award Party Act) := do
  if {caseFile.ref with debtor := original.debtor} != original || caseFile.ref != loss.ref then throw .scope
  let mut found := false
  let mut unresolved := none
  let related := acts.filter (·.ref == original)
  for x in related do
    if related.any (fun other => other.id == x.id && other != x) then throw (.conflictingEntry x.id)
    -- Для работника по ст. 402 внешний ответчик известен даже до установления фактов действия.
    if caseFile.ref.debtor != original.debtor &&
        (x.performer != caseFile.ref.debtor || x.service.role == .employee) then continue
    match x.resolve cut asOf with
    | .ok (some a) => if a.claim == caseFile.ref then found := true
    | .ok none => pure ()
    | .error (.factNeeded key) => unresolved := some key
    | .error issue => throw issue
  if !found then
    if let some key := unresolved then throw (.factNeeded key)
  caseFile.award loss (if found then some caseFile.ref else none) cut asOf pay

/-- При установленном действии работника в исполнение обязанности требования
по ст. 402 сохраняют тех же должника, кредитора и эпизод. -/
theorem employeeKeepsClaim [DecidableEq Key] [DecidableEq Party] (x : Conduct Key Party)
    (cut asOf : Moment) (a : Attribution Key Party) (employee : x.service.role = .employee)
    (matched : x.resolve cut asOf = .ok (some a)) : a.claim = x.ref := by
  simp only [Conduct.resolve,employee] at matched
  repeat' split at matched
  all_goals simp_all [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  exact (congrArg Attribution.claim matched).symm

end Obligations.PerformanceActors
