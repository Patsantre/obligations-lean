import Obligations.StatutoryTransfer

/-! Имущество умершего или прекратившейся организации. Для отдельного
денежного требования учитываем только уже установленное распределение
самого права. Доли в общей наследственной массе его сами не устанавливают. -/
namespace Obligations.ClaimTransfer.Statutory
open Surety (Moment)
variable {Key Party Item Act : Type}

structure Entitlement (Key Party : Type) where
  id : Key
  successor : Party
  part : Portion
  title : Evidence
  deriving DecidableEq

inductive UniversalEvent where | inheritance | division deriving DecidableEq

structure Succession (Key Party Item : Type) where
  ledger : File Key Party Item
  event : UniversalEvent
  openingEstablished : Evidence
  /-- Установлены отдельные права именно с момента перехода. -/
  allocatedAtOpening : Bool
  successors : List (Entitlement Key Party)

structure AllocatedPayment (Key Party Item : Type) where
  entitlement : Key
  entry : Entry Key (Posting Key Party Item)
  deriving DecidableEq

/-- Остаток берётся один раз до перехода. Возвращаются только проверенные
индивидуальные части. Сумма должна исчерпывать оставшееся требование. -/
def Succession.partition [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (s : Succession Key Party Item)
    (asOf : Moment) : Except Problem (List (Entitlement Key Party × Nat)) := do
  let f := s.ledger
  let m := f.proposal.move
  if asOf.before m.effective then throw .chronology
  if m.right != f.claim.id || m.fromParty != f.claim.creditor || m.debtor != f.claim.debtor then throw .differentRight
  let amount ← priorPrincipal f
  if amount = 0 then return []
  if f.claim.character != .ordinary then throw .successionRegime
  if let .decided true known := s.openingEstablished then
    if known.before m.effective then throw .chronology
  if s.openingEstablished.atTime asOf != some true then throw .successionEvidence
  if !s.allocatedAtOpening then throw .identifySuccessors
  let mut allocated := 0
  let mut parts : List (Entitlement Key Party × Nat) := []
  let distinct := s.successors.eraseDups
  if (distinct.map Entitlement.id).eraseDups.length != distinct.length then throw .allocation
  for e in distinct do
    if let .decided true known := e.title then
      if known.before m.effective then throw .chronology
    let some entitled := e.title.atTime asOf | throw .successionEvidence
    if !entitled then continue
    if e.successor = f.claim.creditor || parts.any (fun x => x.1.successor = e.successor) then throw .allocation
    if let .amount n := e.part then if amount < n then throw .allocation
    let qty ← e.part.resolve amount |>.mapError Problem.account
    allocated := allocated+qty
    parts := (e,qty) :: parts
  if allocated != amount then throw .identifySuccessors
  return parts.reverse

/-- Проводки после перехода относятся к данной выделенной части. Сумма на
день открытия уже учитывает прежние платежи по всему требованию. -/
def Succession.claimsAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (s : Succession Key Party Item)
    (cut asOf : Moment) (payments : List (AllocatedPayment Key Party Item))
    (perform : Item → Nat → Act) : Except Problem (List (Obligation Party Act)) := do
  let f := s.ledger
  let m := f.proposal.move
  if cut.before m.effective || asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw (.account .incompleteHistory)
  let parts ← s.partition asOf
  let rows := (payments.filter (fun x => x.entry.right == f.claim.id && !cut.before x.entry.time)).eraseDups
  for original in f.payments do
    if original.right = f.claim.id && !original.time.before m.effective && !cut.before original.time then
      if !rows.any (·.entry == original) then throw .allocation
  for r in rows do
    if r.entry.time.before m.effective then throw .chronology
    if !parts.any (fun x => x.1.id == r.entitlement) then throw .allocation
    if rows.any (fun x => x.entry.id == r.entry.id && x != r) then throw (.account .conflict)
  let mut duties := []
  for (e,qty) in parts do
    let p : Proposal Key Party := {id := e.id,move := {m with toParty := e.successor},route := .byLaw .succession true}
    let basis := match s.event with
      | .inheritance => Basis.inheritance e.title .whole
      | .division => .reorganization .division s.openingEstablished (some .whole)
    let branch : Case Key Party Item := {ledger := {f with
      claim := {f.claim with quantity := qty},proposal := p,notices := [],proofs := []
      payments := (rows.filter (·.entitlement == e.id)).map AllocatedPayment.entry},basis}
    let a ← branch.atTime cut asOf
    if let some duty := a.claim branch.ledger.claim perform then duties := duty :: duties
  return duties.reverse

end Obligations.ClaimTransfer.Statutory
