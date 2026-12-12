import Obligations.TransferredPrincipal
import Obligations.AssignmentWarranty

/-! Сарбаш, гл. 6, § 6, с. 320–322. Одно заявление против приобретателя
делимого денежного требования с единым сроком. Книга главы 4 задаёт переходы,
принадлежность долей и исполнение, признанное надлежащим. -/
namespace Obligations.AssignedSetoff
open Surety (Moment)
open Discharge (Target Extent Book)
open Subsidiary (Portion)
open ClaimTransfer (Series)
variable {Party : Type}

inductive Reading where | sarbash2016 | plenum54 deriving DecidableEq

/-- Установлено ли, что специальная норма о досрочном зачёте действует
и против приобретателя. Для обычного срочного требования это не требуется. -/
inductive EarlyScope where | unresolved | originalOnly | includesAssignee deriving DecidableEq

abbrev Case := ClaimTransfer.Principal

/-- Юридическое основание указано для индивидуализированного встречного долга.
Само требование может возникнуть позднее. Его дату даёт исходная книга. -/
structure Basis (Party : Type) where
  id : String
  counter : Target String Party
  arisen : Moment
  established : Bool := true

inductive Issue where
  | transfer (why : ClaimTransfer.Issue)
  | history (why : Damages.Issue String)
  | notice (why : ClaimTransfer.Defences.Problem)
  | scope | earlySetoffScope
  deriving DecidableEq

/-- Количество старших единиц, которыми должник вправе распорядиться к
моменту заявления при конкретной дате сообщения об уступке. -/
def eligible (reading : Reading) (n : Setoff.Notice Party) (d : Discharge.Duty String Party)
    (basis delivered : Moment) (boundary : Option Moment) : Except Issue Nat := do
  let schedule := d.case.schedule
  if delivered.before basis || !ClaimTransfer.Defences.survives basis boundary ||
      (reading == .sarbash2016 && !ClaimTransfer.Defences.survives schedule.opens boundary) then return 0
  match n.active.term with
  | .onDemand _ | .noDeadline _ => return schedule.units
  | .dated _ | .installments .. =>
    let parts ← (n.activeCalendar d).mapError Issue.history
    return parts.foldl (fun amount p =>
      if !delivered.before p.when && (reading == .plenum54 || !boundary.any (fun t => !p.when.before t))
      then amount+p.amount else amount) 0

private def intersect (a b : Portion) : Portion :=
  let lo := max a.lo b.lo
  ⟨lo,max lo (min a.hi b.hi)⟩

/-- Часть встречного требования, одновременно охваченная заявлением
и доступная по сроку и дате уведомления об уступке. -/
def activePortion (asked : Portion) (amount : Nat) := intersect asked ⟨0,amount⟩

/-- Проводки по зафиксированной версии получения сообщения об уступке. -/
def postAtBoundary [DecidableEq Party] (book : Book String Party) (holder : Party)
    (unchanged : Setoff.Result Party) (asked assigned : Portion) (reading : Reading)
    (notice : Setoff.Notice Party) (counter : Discharge.Duty String Party)
    (basis cut : Moment) (boundary : Option Moment) : Except Issue (Setoff.Result Party) := do
  let amount ← eligible reading notice counter basis cut boundary
  let active := activePortion asked amount
  if active.hi == active.lo || assigned.hi == assigned.lo then return unchanged
  let limited := {notice with
    active := {notice.active with extent := .part active}
    passive := {notice.passive with extent := .part assigned}}
  (Setoff.postAssigned book limited holder cut).mapError Issue.history

structure Result (Party : Type) where
  notice : Setoff.Notice Party
  basis : Basis Party
  originalCreditor : Party
  originalDeal : String
  holder : Party
  retained : Nat
  holderBefore : Nat
  ledger : Setoff.Result Party
  withinShare : ledger.applied notice.id ≤ holderBefore

def Result.applied (r : Result Party) := r.ledger.applied r.notice.id

def Result.holderRemaining (r : Result Party) := r.holderBefore-r.applied

/-- Уступленная и оставленная цеденту части вместе теряют ровно ту сумму,
которую общая книга провела по встречному требованию. -/
theorem sharesAfterSetoff (r : Result Party) :
    r.retained + r.holderRemaining + r.applied = r.retained + r.holderBefore := by
  have within : r.applied ≤ r.holderBefore := r.withinShare
  unfold Result.holderRemaining
  omega

/-- Что именно возникло между цедентом и цессионарием, решает модель
ст. 390 по условиям их договора и фактам дела. -/
def postedObjectionEvidence [DecidableEq Party] (ledger : Setoff.Result Party)
    (n : Setoff.Notice Party) (basis : Basis Party) (originalCreditor : Party) (originalDeal : String)
    (w : ClaimTransfer.Warranty.Case String Party Item) (causedByAssignor : Bool) (proved : Moment) :=
  if ledger.applied n.id == 0 || w.deal != originalDeal || proved.before ledger.asOf then none else
  w.objectionEvidence ⟨basis.id,n.passive.target.duty,n.declarant,.original,
    originalCreditor,basis.arisen,none,basis.established⟩ causedByAssignor proved

def Result.objectionEvidence [DecidableEq Party] (r : Result Party)
    (w : ClaimTransfer.Warranty.Case String Party Item) (causedByAssignor : Bool) (proved : Moment) :=
  postedObjectionEvidence r.ledger r.notice r.basis r.originalCreditor r.originalDeal w causedByAssignor proved

/-- Связь между результатом зачёта и состоянием цепочки уступок
на момент получения конкретного заявления. -/
def FromAccount [DecidableEq Party] (c : Case Party) (n : Setoff.Notice Party)
    (basis : Basis Party) (r : Result Party) : Prop :=
  ∃ cut state, n.delivered = some cut ∧ c.chain.atTime cut = .ok state ∧
    r.notice = n ∧ r.basis = basis ∧ r.originalCreditor = c.chain.base.claim.creditor ∧
    r.originalDeal = c.chain.base.proposal.id ∧ r.holder = state.account.holder ∧
    r.retained = state.account.retained ∧ r.holderBefore = state.account.holderBalance

private def assessCertified [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope := EarlyScope.unresolved) :
    Except Issue (Option {r : Result Party // FromAccount c n basis r}) := do
  match delivered : n.delivered with
  | none => return none
  | some cut =>
    let price := c.price
    let f := c.chain.base
    if !f.claim.monetary || !(price.subject matches .money _) || n.passive.target != price.target ||
        n.passive.term != price.term || n.passive.subject != price.subject || basis.counter != n.active.target ||
        other.duties.any (·.target == price.target) || other.records.any (·.target == price.target) ||
        other.pacts.any (fun p => p.legs.any (·.target == price.target)) then throw .scope
    let state ← match run : c.chain.atTime cut with
      | .error e => throw (Issue.transfer e)
      | .ok s => pure (⟨s,run⟩ : {s // c.chain.atTime cut = .ok s})
    let a := state.val.account
    let (grant,duty) ← (c.snapshot cut).mapError Issue.transfer
    let book := {other with duties := duty :: other.duties}
    let unchanged ← (Setoff.evaluate book [] cut).mapError Issue.history
    let result := fun (ledger : Setoff.Result Party) =>
      if h : ledger.applied n.id ≤ a.holderBalance then
        .ok (some ⟨Result.mk n basis f.claim.creditor f.proposal.id a.holder a.retained a.holderBalance ledger h,
          cut,state.val,delivered,state.property,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
      else Except.error Issue.scope
    let some g := grant | return ← result unchanged
    if !basis.established || n.recipient != a.holder || n.declarant != f.claim.debtor ||
        n.active.target.debtor != f.claim.creditor || n.active.target.creditor != f.claim.debtor ||
        n.limit == some 0 then return ← result unchanged
    -- Остаток вычислен после платежей с отметкой cut. Если спорная доля
    -- закрылась именно в этот момент, очерёдность проверит общая книга зачёта.
    if a.holderBalance == 0 && !duty.case.ends.any (fun e =>
        e.when == cut && e.part.lo < g.part.hi && g.part.lo < e.part.hi) then return ← result unchanged
    let counter ← (other.findDuty n.active.target).mapError Issue.history
    if counter.case.schedule.opens.before basis.arisen then throw (.history .chronology)
    if cut.before counter.case.schedule.opens then return ← result unchanged
    let asked ← (counter.range n.active.extent).mapError Issue.history
    let assigned := intersect g.part (← (duty.range n.passive.extent).mapError Issue.history)
    let dates ← (ClaimTransfer.Defences.originalNoticeDates c.chain cut {awareness}).mapError Issue.notice
    let applyAt := fun notice boundary =>
      postAtBoundary book a.holder unchanged asked assigned reading notice counter basis.arisen cut boundary
    let evaluate := fun notice => do
      let actual ← applyAt notice dates.certain
      if dates.earliestPossible != dates.certain then
        let possible ← applyAt notice dates.earliestPossible
        if possible.entries != actual.entries then throw (.notice .delivery)
      return actual
    let ordinary := {n with activeEarlyByLaw := none}
    let ledger ← match n.activeEarlyByLaw, earlyScope with
      | none, _ | _, .includesAssignee => evaluate n
      | _, .originalOnly => evaluate ordinary
      | some _, .unresolved =>
        match evaluate n, evaluate ordinary with
        | .ok a, .ok b => if a.entries == b.entries then pure a else throw .earlySetoffScope
        | .error e, .error f => if e == f then throw e else throw .earlySetoffScope
        | _, _ => throw .earlySetoffScope
    return ← result ledger

/-- Срез на момент доставки одного заявления. Из книги требований берутся
другие обязанности (включая встречную), а выписка по цене строится из той
же истории, в которой проверена принадлежность. Недоставленное заявление
не создаёт события. Последующие заявления оцениваются по их собственным фактам. -/
def assess [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading := Reading.sarbash2016)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope := EarlyScope.unresolved) : Except Issue (Option (Result Party)) :=
  (assessCertified c other basis n reading awareness earlyScope).map (Option.map Subtype.val)

theorem assessed_account [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assess c other basis n reading awareness earlyScope = .ok (some r)) : FromAccount c n basis r := by
  unfold assess at run
  cases h : assessCertified c other basis n reading awareness earlyScope with
  | error => simp [h,Except.map] at run
  | ok o =>
    cases o with
    | none => simp [h,Except.map] at run
    | some v =>
      have eq : v.val = r := by simpa [h,Except.map] using run
      exact eq ▸ v.property

end Obligations.AssignedSetoff
