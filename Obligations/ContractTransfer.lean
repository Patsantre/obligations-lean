import Obligations.AssumedRights
import Obligations.StatutoryDebtAccount

/-! Сарбаш, гл. 4, § 16, с. 248–249. Соглашение о передаче всей позиции
участника двустороннего договора. Факты относятся к одному соглашению,
а состав требований и обязанностей — к исходному договору. -/
namespace Obligations.ContractTransfer
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Item : Type}

structure Credit (Key Party Item : Type) where
  origin : ClaimTransfer.Future.Right Key Party Item
  limits : ClaimTransfer.Future.Restrictions Key Party := {}

structure Duty (Key Party Item : Type) where
  source : DebtAssumption.Source Key Party Item
  /-- Установлено, что весь этот отдельный взнос — встречное исполнение
  за пользование, предоставленное арендодателем в данный момент. -/
  useReceived : Option Moment := none

inductive PowerKind (Key : Type) where
  | directDebit (debt : Key) | other (description : Key)
  deriving DecidableEq

structure Power (Key Party : Type) where
  id : Key
  holder : Party
  against : Party
  kind : PowerKind Key
  starts : Moment
  ends : Option Moment := none

structure Inventory (Key Party Item : Type) where
  contract : Key
  leaving : Party
  counterparty : Party
  /-- Подтверждена полнота сведений об исходной позиции для оцениваемого
  среза, включая определимые будущие взносы и условия договора. -/
  completeThrough : Moment
  credits : List (Credit Key Party Item)
  duties : List (Duty Key Party Item)
  powers : List (Power Key Party) := []

structure InvalidTerm (Key Party : Type) where
  ref : DebtAssumption.Ref Key Party
  term : Key
  /-- Когда стало известно, что именно условие соглашения о передаче
  недействительно с его совершения. -/
  established : Moment

structure Severability (Key Party : Type) where
  ref : DebtAssumption.Ref Key Party
  invalidTerms : List Key
  /-- Установлено, что соглашение было бы совершено без этих условий. -/
  survives : Evidence

structure LeaseRule (Key Party : Type) where
  ref : DebtAssumption.Ref Key Party
  statute : Key
  /-- По конкретному договору установлены все предпосылки законного перенайма
  без согласия арендодателя, включая применимые требования об уведомлении. -/
  eligible : Evidence
  /-- Первый момент, когда выполнены специальные условия закона. -/
  lawfulFrom : Moment

structure Case (Key Party Item : Type) where
  source : Inventory Key Party Item
  agreement : DebtAssumption.Agreement Key Party
  facts : DebtAssumption.Facts Key Party
  history : ClaimTransfer.Future.History Key Party Item
  performance : List (ClaimTransfer.Entry Key (DebtAssumption.Posting Key Party Item)) := []
  /-- Идентифицированный по выписке плательщик и назначение каждой перенесённой операции. -/
  carriedCapacity : Key → Option (DebtAssumption.Capacity Key Party) := fun _ => none
  pleas : List (DebtAssumption.LimitationPlea Key Party) := []
  invalid : List (InvalidTerm Key Party) := []
  severability : Option (Severability Key Party) := none
  lease : Option (LeaseRule Key Party) := none
  /-- Действительное внешнее условие, по которому уже возникший арендный
  долг остаётся исключительно за прежним арендатором. -/
  retainedRent : List Key := []

inductive Issue where
  | scope | inventory | incomplete | qualification | titleEffect | consentEvidence | severabilityEvidence | dates
  | debt (why : DebtAssumption.Problem) | right (why : ClaimTransfer.Future.Problem)
  | ledger (why : ClaimTransfer.Issue)
  deriving DecidableEq

inductive Status where
  | pending (why : DebtAssumption.Finding)
  | replaced | severed | invalid
  deriving DecidableEq

structure Decision (Key : Type) where
  status : Status
  /-- Момент, к которому относится распоряжение, в том числе недействительное. -/
  disposition : Option Moment
  defective : List Key := []
  leaseWithoutConsent : Bool := false
  deriving DecidableEq

def Decision.moves [DecidableEq Key] (s : Decision Key) (id : Key) :=
  (s.status == .replaced || s.status == .severed) && !s.defective.contains id

def Decision.voidFor [DecidableEq Key] (s : Decision Key) (id : Key) :=
  s.status == .invalid || (s.status == .severed && s.defective.contains id)

private def Case.ids (c : Case Key Party Item) :=
  c.source.credits.map (fun x => x.origin.claim.id) ++ c.source.duties.map (fun x => x.source.claim.id) ++ c.source.powers.map Power.id

private def Case.check [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item) (cut asOf : Moment) : Except Issue Unit := do
  let r := c.agreement.ref
  if asOf.before cut then throw .dates
  if c.source.completeThrough.before cut || c.history.register.completeThrough.before asOf then throw .incomplete
  if c.source.contract != r.contract || r.debt != r.contract || c.source.leaving != r.original || c.source.counterparty != r.creditor ||
      c.agreement.signers == .creditorAndIncoming || (c.agreement.clause != .ordinary && c.agreement.clause != .release) then throw .scope
  let ids := c.ids
  if ids.isEmpty || ids.eraseDups.length != ids.length then throw .inventory
  for x in c.source.credits do
    let a := x.origin
    if a.contract != r.contract || a.claim.creditor != r.original || a.claim.debtor != r.creditor ||
        x.limits.scope.principal != .whole || a.acquiredUnder.isSome || a.arose != a.available then throw .inventory
  for x in c.source.duties do
    let a := x.source
    if a.contract != r.contract || a.claim.creditor != r.creditor || a.claim.debtor != r.original then throw .inventory
  for p in c.source.powers do
    if p.ends.any (·.before p.starts) then throw .dates
    if !((p.holder == r.original && p.against == r.creditor) || (p.holder == r.creditor && p.against == r.original)) then throw .inventory
    if let .directDebit debt := p.kind then
      if p.holder != r.creditor || !c.source.duties.any (fun d => d.source.claim.id == debt && d.source.claim.monetary) then throw .inventory
  if c.retainedRent.any (fun id => !c.source.duties.any (fun d => d.source.claim.id == id && d.useReceived.isSome)) then throw .inventory
  if c.invalid.any (fun i => i.ref == r && !ids.contains i.term) then throw .inventory

/-- Распоряжение правом из договорной позиции. Сторона, подписавшая
трёхстороннее соглашение обо всём договоре, выразила и согласие на эту
уступку. При двух подписях согласие на уступку проверяется по её досье. -/
def Case.creditFile [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (x : Credit Key Party Item) (start : Option Moment) (cut asOf : Moment) (invalid := false) :
    Except Issue (Option (ClaimTransfer.File Key Party Item)) := do
  let r := c.agreement.ref
  let a := x.origin
  let some stamp := start | return (← (a.beforeAgreement c.history r.agreement r.incoming cut asOf).mapError Issue.right).file
  let d : ClaimTransfer.Future.Deal Key Party Item := {
    id := r.agreement,assignor := r.original,assignee := r.incoming,agreed := stamp,
    description := {selection := .each,contract := some r.contract}}
  let effective := ClaimTransfer.Future.later a.available stamp
  if invalid then
    let prior ← (a.beforeAgreement c.history r.agreement r.incoming cut asOf).mapError Issue.right
    return prior.file.map (fun f =>
      let proposal := {f.proposal with
        move := {f.proposal.move with effective}
        route := .agreement true true
        invalidWithContract := true}
      {f with terms := x.limits.terms,scope := x.limits.scope,proposal})
  let vote : ClaimTransfer.Admission.Assent Key Party :=
    ⟨r.agreement,⟨a.claim.id,r.creditor,r.original,r.incoming,effective⟩,r.creditor,stamp,false⟩
  let limits := if c.agreement.signers == .three then {x.limits with assents := vote :: x.limits.assents} else x.limits
  let snap ← (d.atTime a c.history cut asOf limits).mapError Issue.right
  return snap.file

private def Case.resolve [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item) (start asOf : Moment)
    (invalid : List Key) (exempt : Bool) : Except Issue (Decision Key) := do
  if invalid.isEmpty then return ⟨.replaced,some start,[],exempt⟩
  let bad := invalid.eraseDups
  let void := Decision.mk .invalid (some start) bad exempt
  let some e := c.severability | return void
  if e.ref != c.agreement.ref || !e.invalidTerms.all bad.contains || !bad.all e.invalidTerms.contains then return void
  let some separate := e.survives.atTime asOf | throw .severabilityEvidence
  return if separate && c.ids.any (fun id => !bad.contains id) then ⟨.severed,some start,bad,exempt⟩ else void

private def Case.formation [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Issue (DebtAssumption.Decision × Bool) := do
  let a := c.agreement
  let ordinary ← (a.decide c.facts cut asOf).mapError Issue.debt
  let some law := c.lease | return (ordinary,false)
  if law.ref != a.ref then throw .scope
  if a.signers != .debtors || ordinary.agreed.isNone then return (ordinary,false)
  let limit := a.notBefore.elim law.lawfulFrom (ClaimTransfer.Future.later law.lawfulFrom)
  let special ← ({a with notBefore := some limit}.leaseWithoutConsent c.facts cut asOf).mapError Issue.debt
  if let some when := special.effective then
    if ordinary.effective.any (fun stamp => !when.before stamp) then return (ordinary,false)
    let some eligible := law.eligible.atTime asOf | throw .consentEvidence
    if eligible then return (special,true)
  else if special.finding == .notYetEffective && ordinary.effective.isNone && law.eligible.atTime asOf == some true then
    return (special,true)
  return (ordinary,false)

def Case.assess [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Issue (Decision Key) := do
  c.check cut asOf
  let a := c.agreement
  let r := a.ref
  let (formation,exempt) ← c.formation cut asOf
  let mut bad := (c.invalid.filter (fun e => e.ref == r && !asOf.before e.established)).map InvalidTerm.term
  let start ← match formation.finding with
    | .transferred => formation.effective.elim (.error Issue.dates) pure
    | .noConsent => do
      let some signed := formation.agreed | throw .dates
      bad := bad ++ c.source.duties.map (fun x => x.source.claim.id)
      if c.source.duties.isEmpty then throw .qualification
      pure (a.notBefore.elim signed (ClaimTransfer.Future.later signed))
    | .form .invalid => return ⟨.invalid,formation.agreed,c.ids,exempt⟩
    | _ => return ⟨.pending formation.finding,none,[],exempt⟩
  if cut.before start then return ⟨.pending .notYetEffective,none,[],exempt⟩
  for d in c.source.duties do
    if c.retainedRent.contains d.source.claim.id && !d.useReceived.any (·.before start) then throw .scope
  if !bad.isEmpty && !c.severability.any (fun e => e.ref == r) then
    return ← c.resolve start asOf bad exempt
  let mut undetermined := []
  for x in c.source.credits do
    let id := x.origin.claim.id
    if bad.contains id then continue
    if cut.before x.origin.available then continue
    let some f ← c.creditFile x (some start) cut asOf | continue
    let transfer ← f.onTransfer |>.mapError Issue.ledger
    match transfer.finding with
    | .annulled _ | .defectiveForm .invalid => bad := id :: bad
    | .passed | .challengeable _ | .noExistingBalance => pure ()
    | _ => undetermined := id :: undetermined
  let result ← c.resolve start asOf bad exempt
  if undetermined.any result.moves then throw .titleEffect
  return result

theorem invalidTermWithoutSeverability [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (first : Key) (others : List Key) (stamp asOf : Moment) (exempt : Bool) (noRuling : c.severability = none) :
    c.resolve stamp asOf (first :: others) exempt =
      .ok ⟨.invalid,some stamp,(first :: others).eraseDups,exempt⟩ := by
  simp [Case.resolve,noRuling,List.isEmpty]
  rfl

end Obligations.ContractTransfer
