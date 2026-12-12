import Obligations.AssumedPerformance
import Obligations.UniversalSuccession

/-! Сарбаш, гл. 4, § 15, с. 247–248. Переход на стороне должника
по юридическому факту. Дата события отличается от даты его подтверждения. -/
namespace Obligations.StatutoryDebt
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence Reorganization)
variable {Key Party Item Act : Type}

structure Ref (Key Party : Type) where
  contract : Key
  debt : Key
  event : Key
  predecessor : Party
  creditor : Party
  occurred : Moment
  deriving DecidableEq

structure HeirFact (Party : Type) where
  person : Party
  accepted : Evidence
  /-- Рыночная стоимость наследственного имущества на день открытия наследства. -/
  value : Option Nat
  deriving DecidableEq

inductive Allocation (Party : Type) where
  | single (person : Party)
  /-- Определён полный круг отвечающих лиц по п. 5 ст. 60. -/
  | jointByLaw (persons : List Party)
  | unresolved

structure Commission (Key Party : Type) where
  transaction : Key
  agent : Party
  principal : Party
  forPrincipal : Evidence
  followsInstructions : Evidence

inductive Ground (Key Party : Type) where
  | inheritance (death survives estateIdentified : Evidence) (heirs : List (HeirFact Party))
  | reorganization (form : Reorganization) (registered : Evidence) (allocation : Allocation Party)
  | commission (declaredBankrupt : Evidence) (deal : Commission Key Party)
  | otherLaw (citation : Key) (trigger : Evidence) (successor : Party)

/-- Специальная норма или существо обязательства могут требовать согласия.
Исход ожидания и обратное действие последующего согласия задаются этой нормой. -/
inductive Source (Key : Type) where | statute (citation : Key) | nature (reason : Key)
inductive ConsentRule (Key : Type) where
  | ordinary
  | required (source : Source Key) (predecessorStillOwes relatesBack : Bool)

structure Assent (Key Party : Type) where
  ref : Ref Key Party
  byParty : Party
  successors : List Party
  effective : Moment
  proved : Moment
  approved : Bool

inductive Stage where | original | passed | personalDutyEnded | estate | awaitingConsent | sameEntity
  deriving DecidableEq

inductive Liability where
  | unlimited | estate (value : Option Nat)
  deriving DecidableEq

structure Holder (Party : Type) where
  person : Party
  liability : Liability
  deriving DecidableEq

def Holder.isHeir (h : Holder Party) := h.liability != .unlimited

structure Outcome (Party : Type) where
  stage : Stage
  holders : List (Holder Party)
  effective : Option Moment := none

structure Case (Key Party Item : Type) where
  ref : Ref Key Party
  debt : DebtAssumption.Source Key Party Item
  ground : Ground Key Party
  consent : ConsentRule Key := .ordinary
  assents : List (Assent Key Party) := []
  establishedThrough : Moment
  journal : List (ClaimTransfer.Entry Key (DebtAssumption.Posting Key Party Item)) := []
  /-- Суммы, зачтённые в наследственный предел этого лица по другим долгам того же наследодателя.
  Поле right записи — идентификатор открытия наследства. -/
  otherEstatePayments : List (ClaimTransfer.Entry Key (Party × Nat)) := []
  pleas : List (DebtAssumption.LimitationPlea Key Party) := []
  carriedCapacity : Key → Option (DebtAssumption.Capacity Key Party) := fun _ => none
  /-- Для перенесённой проводки после открытия наследства установлено, чей
  лимит она использовала. some none — платёж из посторонних средств. -/
  estateCharge : Key → Option (Option Party) := fun _ => none

inductive Issue where
  | chronology | incomplete | evidence | wrongDebt | identifySuccessor | scope | valuation | wrongPayment | capacity
  | ledger (why : ClaimTransfer.Issue)
  deriving DecidableEq

private def proved (fact : Evidence) (asOf : Moment) : Except Issue Bool :=
  (fact.atTime asOf).elim (.error .evidence) Except.ok

private def occurred (fact : Evidence) (time asOf : Moment) : Except Issue Bool := do
  if let .decided true known := fact then
    if known.before time then throw .chronology
  proved fact asOf

private def Ref.before (r : Ref Key Party) (stage := Stage.original) : Outcome Party :=
  ⟨stage,[⟨r.predecessor,.unlimited⟩],none⟩

private def Case.byEvent [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (asOf : Moment) : Except Issue (Outcome Party) := do
  let r := c.ref
  let passed := fun (who : List (Holder Party)) => Outcome.mk .passed who (some r.occurred)
  match c.ground with
  | .inheritance death survives identified heirs =>
    if !(← occurred death r.occurred asOf) then return r.before
    if !(← proved survives asOf) then return ⟨.personalDutyEnded,[],some r.occurred⟩
    if !(← proved identified asOf) then
      if heirs.any (fun h => h.accepted.atTime asOf == some true) then throw .identifySuccessor
      return ⟨.estate,[],some r.occurred⟩
    let mut holders := []
    for h in heirs.eraseDups do
      if ← occurred h.accepted r.occurred asOf then
        if h.person == r.predecessor then throw .identifySuccessor
        if holders.any (fun (p : Holder Party) => p.person == h.person) then throw .identifySuccessor
        holders := ⟨h.person,.estate h.value⟩ :: holders
    if holders.isEmpty then throw .identifySuccessor
    return passed holders.reverse
  | .reorganization form registered allocation =>
    if !(← occurred registered r.occurred asOf) then return r.before
    if form == .conversion then return r.before .sameEntity
    match allocation with
    | .unresolved => throw .identifySuccessor
    | .single who =>
      if who == r.predecessor && form == .spinoff then return r.before .sameEntity
      return passed [⟨who,.unlimited⟩]
    | .jointByLaw who =>
      let persons := who.eraseDups
      if persons.length < 2 || (form != .spinoff && form != .division) ||
          (form == .division && persons.contains r.predecessor) ||
          (form == .spinoff && !persons.contains r.predecessor) then throw .identifySuccessor
      return passed (persons.map (fun p => ⟨p,.unlimited⟩))
  | .commission declared deal =>
    if !(← occurred declared r.occurred asOf) then return r.before
    if deal.transaction != r.contract || deal.agent != r.predecessor then return r.before
    match deal.forPrincipal.atTime asOf,deal.followsInstructions.atTime asOf with
    | some false,_ | _,some false => return r.before
    | some true,some true => return passed [⟨deal.principal,.unlimited⟩]
    | _,_ => throw .evidence
  | .otherLaw _ trigger who =>
    if !(← occurred trigger r.occurred asOf) then return r.before
    return passed [⟨who,.unlimited⟩]

def Case.atTime [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Issue (Outcome Party) := do
  let r := c.ref
  if r.debt != c.debt.claim.id || r.contract != c.debt.contract || r.predecessor != c.debt.claim.debtor ||
      r.creditor != c.debt.claim.creditor || r.creditor == r.predecessor then throw .wrongDebt
  if cut.before c.debt.time || asOf.before cut || r.occurred.before c.debt.time ||
      (!c.debt.includeOpening && r.occurred == c.debt.time) then throw .chronology
  if c.establishedThrough.before asOf || c.debt.through.before cut then throw .incomplete
  if cut.before r.occurred then return r.before
  let result ← c.byEvent asOf
  if result.stage != .passed then return result
  let people := result.holders.map Holder.person
  if people.contains r.creditor then throw .scope
  if people.contains r.predecessor && people.length == 1 then throw .identifySuccessor
  let .required _ oldStillLiable back := c.consent | return result
  let mut dates := []
  let mut possible := false
  for a in c.assents do
    if a.ref != r || a.byParty != r.creditor || !a.approved || !people.all a.successors.contains ||
        !a.successors.all people.contains || (if back then asOf.before a.effective else cut.before a.effective) then continue
    if asOf.before a.proved then possible := true else dates := a.effective :: dates
  let some first := dates.foldl (fun best x => some (best.elim x (fun y => if x.before y then x else y))) none
    | if possible then throw .evidence else return ⟨.awaitingConsent,if oldStillLiable then (r.before).holders else [],none⟩
  if possible && !back && r.occurred.before first then throw .evidence
  return {result with effective := some (if back || first.before r.occurred then r.occurred else first)}

/-- При одном принявшем наследнике дата открытия наследства определяет переход,
а сведения о стоимости наследства составляют отдельный предел ответственности. -/
theorem Case.singleHeir [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (heir : Party) (value : Option Nat) (accepted cut known : Moment)
    (ground : c.ground = .inheritance (.decided true c.ref.occurred) (.decided true c.ref.occurred)
      (.decided true accepted) [⟨heir,.decided true accepted,value⟩])
    (ordinary : c.consent = .ordinary)
    (scope : c.ref.debt = c.debt.claim.id ∧ c.ref.contract = c.debt.contract ∧
      c.ref.predecessor = c.debt.claim.debtor ∧ c.ref.creditor = c.debt.claim.creditor)
    (different : c.ref.creditor ≠ c.ref.predecessor ∧ heir ≠ c.ref.creditor ∧ heir ≠ c.ref.predecessor)
    (dates : cut.before c.debt.time = false ∧ known.before cut = false ∧
      c.ref.occurred.before c.debt.time = false ∧
      (!c.debt.includeOpening && c.ref.occurred == c.debt.time) = false ∧
      c.establishedThrough.before known = false ∧ c.debt.through.before cut = false)
    (proofs : accepted.before c.ref.occurred = false ∧ known.before accepted = false ∧
      known.before c.ref.occurred = false) :
    c.atTime cut known = .ok (if cut.before c.ref.occurred then
      ⟨.original,[⟨c.ref.predecessor,.unlimited⟩],none⟩ else
      ⟨.passed,[⟨heir,.estate value⟩],some c.ref.occurred⟩) := by
  obtain ⟨debt,contract,old,creditor⟩ := scope
  obtain ⟨oc,hc,ho⟩ := different
  obtain ⟨opening,clock,eventTime,inclusive,complete,ledger⟩ := dates
  obtain ⟨sequence,acceptedProof,deathProof⟩ := proofs
  have self : c.ref.occurred.before c.ref.occurred = false := by simp [Moment.before]
  have no {a b : Party} (ne : a ≠ b) : (a == b) = false := by simpa using ne
  cases stage : cut.before c.ref.occurred <;>
    simp [Case.atTime,Case.byEvent,Ref.before,ground,ordinary,proved,occurred,Evidence.atTime,
      ← debt,← contract,← old,← creditor,no oc,no hc,no ho,no (Ne.symm hc),no (Ne.symm ho),ho,hc,
      opening,clock,eventTime,inclusive,complete,ledger,sequence,acceptedProof,deathProof,self,stage,
      bind,Except.bind,pure,Except.pure,Option.elim,List.forIn,List.forIn.loop,List.eraseDups,List.eraseDups.loop,List.contains,List.elem,List.isEmpty]

/-- При общем правиле ст. 392.2 добавление или удаление любых заявлений
кредитора сохраняет весь результат, включая дату и состав должников. -/
theorem Case.ordinaryIgnoresAssents [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (ordinary : c.consent = .ordinary) (votes : List (Assent Key Party)) (cut asOf : Moment) :
    ({c with assents := votes}).atTime cut asOf = c.atTime cut asOf := by
  simp [Case.atTime, Case.byEvent, ordinary]

end Obligations.StatutoryDebt
