import Obligations.DamageValuation

/-! Сарбаш, гл. 5, § 9, с. 283–285. Ограничение размера убытков по
определённому обязательству или нарушению. -/
namespace Obligations.Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party : Type}

structure Ref (Key Party : Type) where
  contract : Key
  duty : Key
  episode : Key
  debtor : Party
  creditor : Party
  occurred : Moment
  deriving DecidableEq

/-- Применимая специальная норма и её уже установленная для этого случая мера.
Поле ceiling задаётся в валюте дела. Один только принцип полного возмещения
не служит специальной мерой по п. 2 ст. 400. -/
structure StatutoryMeasure (Key : Type) where
  provision : Key
  actualOnly : Bool := false
  ceiling : Option Nat := none

structure CapClause (Key : Type) where
  id : Key
  agreed : Moment
  cap : Nat
  adhesion : Evidence
  consumerCreditor : Evidence
  intentionalBreach : Evidence
  /-- Иной самостоятельный запрет применять эту оговорку к данному нарушению. -/
  otherBar : Evidence
  /-- Завершение исследования доказательств по отсутствию умысла. -/
  intentRecordClosed : Option Moment := none

structure LimitTerms (Key Party : Type) where
  ref : Ref Key Party
  statute : Option (StatutoryMeasure Key) := none
  clause : Option (CapClause Key) := none

inductive ClauseStatus (Key : Type) where
  | absent | noReduction | applies | void400 | void401 | absenceNotProved | otherBar | unresolved (issue : Issue Key)
  deriving DecidableEq

/-- Пункт 2 ст. 400 в прочтении Сарбаша на с. 285. Статус относится
к оговорке, которая снижает ответственность. Прочие условия её заключения
и применимость к сторонам, долгу и эпизоду установлены во входном деле. -/
def LimitTerms.clauseStatus (terms : LimitTerms Key Party) (cut asOf : Moment)
    (establishedLegalCap : Option Nat := none) : ClauseStatus Key := Id.run do
  let some c := terms.clause | return .absent
  if cut.before c.agreed then return .absent
  if (terms.statute.bind (·.ceiling)).any (· ≤ c.cap) || establishedLegalCap.any (· ≤ c.cap) then
    return .noReduction
  let early := c.agreed.before terms.ref.occurred
  let adhesion := c.adhesion.atTime asOf
  let consumer := c.consumerCreditor.atTime asOf
  let protectedCase := early && (terms.statute.isSome || establishedLegalCap.isSome)
  if protectedCase && (adhesion == some true || consumer == some true) then return .void400
  let closed := c.intentRecordClosed.filter (fun t => !asOf.before t && !t.before terms.ref.occurred)
  let intent := c.intentionalBreach.atTime (closed.getD asOf)
  if early && intent == some true then return .void401
  if early && closed.isSome && intent.isNone then return .absenceNotProved
  let other := c.otherBar.atTime asOf
  if other == some true then return .otherBar
  if other.isNone || (protectedCase && (adhesion.isNone || consumer.isNone)) then
    return .unresolved (.factNeeded c.id)
  if early && intent.isNone then return .unresolved .intentEvidence
  return .applies

inductive Limit where
  | full
  /-- Применимость предела именно к убыткам по этому нарушению установлена. -/
  | byLaw (cap : Nat)
  /-- Предварительная оговорка, остальные предпосылки которой уже установлены. -/
  | inAdvance (cap : Nat) (intentional : Evidence)

def Limit.apply (l : Limit) (n : Nat) (asOf : Moment) : Except (Issue Key) Nat := do
  match l with
  | .full => return n
  | .byLaw cap => return min n cap
  | .inAdvance cap intentional =>
    if n ≤ cap then return n
    let some intent := intentional.atTime asOf | throw .intentEvidence
    return if intent then n else cap

/-- Из нескольких применимых ограничений действует самое тесное.
Неопределённость по оговорке существенна только если она меняет результат. -/
def LimitTerms.bound (terms : LimitTerms Key Party) (existing : Limit) (n : Nat)
    (cut asOf : Moment) : Except (Issue Key) Nat := do
  let statutory := (terms.statute.bind (·.ceiling)).elim n (min n)
  let some clause := terms.clause | return ← existing.apply statutory asOf
  let legacyLaw := match existing with | .byLaw cap => some cap | _ => none
  match terms.clauseStatus cut asOf legacyLaw with
  | .applies => existing.apply (min statutory clause.cap) asOf
  | .unresolved issue =>
    let x ← existing.apply statutory asOf
    if x ≤ clause.cap then return x
    throw issue
  | _ => existing.apply statutory asOf

/-- Для любого дела с установленной законом мерой достаточно одного из
двух признаков, выделенных автором. Ни умысел, ни второй признак для
этого основания ничтожности доказывать не требуется. -/
theorem protectedAdvanceClause (r : Ref Key Party) (law : StatutoryMeasure Key)
    (c : CapClause Key) (cut asOf : Moment)
    (inForce : cut.before c.agreed = false) (early : c.agreed.before r.occurred = true)
    (reduces : law.ceiling.any (· ≤ c.cap) = false)
    (protectedParty : (c.adhesion.atTime asOf == some true || c.consumerCreditor.atTime asOf == some true) = true) :
    (LimitTerms.mk r (some law) (some c)).clauseStatus cut asOf = .void400 := by
  simp [LimitTerms.clauseStatus,inForce,reduces,early,protectedParty,Option.bind]
  rfl

end Obligations.Damages
