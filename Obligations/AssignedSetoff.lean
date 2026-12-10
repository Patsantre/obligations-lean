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
  | scope
  deriving DecidableEq

/-- Количество старших единиц, которыми должник вправе распорядиться к
моменту заявления при конкретной дате сообщения об уступке. -/
private def eligible (reading : Reading) (term : Setoff.Term) (basis opened delivered : Moment)
    (boundary : Option Moment) (face : Nat) :=
  if delivered.before basis || !ClaimTransfer.Defences.survives basis boundary ||
      (reading == .sarbash2016 && !ClaimTransfer.Defences.survives opened boundary) then 0
  else match term with
  | .onDemand _ | .noDeadline _ => face
  | .dated parts | .installments _ parts => parts.foldl (fun amount p =>
    if !delivered.before p.when && (reading == .plenum54 || !boundary.any (fun t => !p.when.before t))
    then amount+p.amount else amount) 0

private def intersect (a b : Portion) : Portion :=
  let lo := max a.lo b.lo
  ⟨lo,max lo (min a.hi b.hi)⟩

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
def Result.objectionEvidence [DecidableEq Party] (r : Result Party)
    (w : ClaimTransfer.Warranty.Case String Party Item) (causedByAssignor : Bool) (proved : Moment) :=
  if r.applied == 0 || w.deal != r.originalDeal || proved.before r.ledger.asOf then none else
  w.objectionEvidence ⟨r.basis.id,r.notice.passive.target.duty,r.notice.declarant,.original,
    r.originalCreditor,r.basis.arisen,none,r.basis.established⟩ causedByAssignor proved

/-- Срез на момент доставки одного заявления. Из книги требований берутся
другие обязанности (включая встречную), а выписка по цене строится из той
же истории, в которой проверена принадлежность. Недоставленное заявление
не создаёт события. Последующие заявления оцениваются по их собственным фактам. -/
def assess [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading := Reading.plenum54)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := []) :
    Except Issue (Option (Result Party)) := do
  let some cut := n.delivered | return none
  let price := c.price
  let f := c.chain.base
  if !f.claim.monetary || !(price.subject matches .money _) || n.passive.target != price.target ||
      n.passive.term != price.term || n.passive.subject != price.subject || basis.counter != n.active.target ||
      other.duties.any (·.target == price.target) || other.records.any (·.target == price.target) ||
      other.pacts.any (fun p => p.legs.any (·.target == price.target)) then throw .scope
  let a := (← (c.chain.atTime cut).mapError Issue.transfer).account
  let (grant,duty) ← (c.snapshot cut).mapError Issue.transfer
  let book := {other with duties := duty :: other.duties}
  let unchanged ← (Setoff.evaluate book [] cut).mapError Issue.history
  let result := fun (ledger : Setoff.Result Party) =>
    if h : ledger.applied n.id ≤ a.holderBalance then
      .ok (some (Result.mk n basis f.claim.creditor f.proposal.id a.holder a.retained a.holderBalance ledger h))
    else Except.error Issue.scope
  let some g := grant | return ← result unchanged
  if !basis.established || n.recipient != a.holder || n.declarant != f.claim.debtor ||
      n.active.target.debtor != f.claim.creditor || n.active.target.creditor != f.claim.debtor ||
      a.holderBalance == 0 || n.limit == some 0 then return ← result unchanged
  let counter ← (other.findDuty n.active.target).mapError Issue.history
  if counter.case.schedule.opens.before basis.arisen then throw (.history .chronology)
  if cut.before counter.case.schedule.opens then return ← result unchanged
  let asked ← (counter.range n.active.extent).mapError Issue.history
  let assigned := intersect g.part (← (duty.range n.passive.extent).mapError Issue.history)
  let dates ← (ClaimTransfer.Defences.originalNoticeDates c.chain cut {awareness}).mapError Issue.notice
  let applyAt := fun (boundary : Option Moment) => do
    let amount := eligible reading n.active.term basis.arisen counter.case.schedule.opens cut boundary counter.case.schedule.units
    let active := intersect asked ⟨0,amount⟩
    if active.hi == active.lo || assigned.hi == assigned.lo then return unchanged
    let limited := {n with active := {n.active with extent := .part active},passive := {n.passive with extent := .part assigned}}
    (Setoff.postAssigned book limited a.holder cut).mapError Issue.history
  let actual ← applyAt dates.certain
  if dates.earliestPossible != dates.certain then
    let possible ← applyAt dates.earliestPossible
    if possible.entries != actual.entries then throw (.notice .delivery)
  return ← result actual

end Obligations.AssignedSetoff
