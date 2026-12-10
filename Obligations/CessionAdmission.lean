import Obligations.ClaimTransferCosts
import Obligations.SuccessiveNotice

/-! Сарбаш, гл. 4, § 7, с. 224–228. Допустимость договорной уступки,
последствия нарушения договора с должником и титул проверяются отдельно. -/
namespace Obligations.ClaimTransfer.Admission
open Surety (Moment)
variable {Key Party Item : Type}

inductive Identity where | ordinary | declaredOnly | essential | unresolved deriving DecidableEq
inductive Covenant (Key : Type) where | none | prohibition | advance (currency : Key) (amount : Nat)
  deriving DecidableEq
inductive Voters (Party : Type) where | everyoneElse | free | only (parties : List Party)
  deriving DecidableEq
structure Arrangement (Key Party : Type) where
  right : Key
  binding : Bool
  effective : Moment
  voters : Voters Party

inductive Group (Key Party : Type) where
  | individual
  /-- Связь товарищей относится именно к уступаемому праву. -/
  | partnership (partners : List Party)
  | solidary (creditors : List Party) (agreement : Option (Arrangement Key Party))

structure Assent (Key Party : Type) where
  deal : Key
  move : IndependentGuarantee.Cession.Move Key Party
  givenBy : Party
  effective : Moment
  waivesAdvance : Bool := false
  deriving DecidableEq

inductive Consequence where | article173_1 | noTransfer | requiresSpecialRule deriving DecidableEq

structure Judgment (Key Party : Type) where
  deal : Key
  move : IndependentGuarantee.Cession.Move Key Party
  claimant : Party
  /-- Вступившее в силу решение именно по основанию отсутствия согласия. -/
  effective : Moment

structure Conditions (Key Party : Type) where
  identity : Identity := .ordinary
  group : Group Key Party := .individual
  covenant : Covenant Key := .none
  assents : List (Assent Key Party) := []
  /-- Доказано знание приобретателя об отсутствии согласия именно этих лиц
  на момент сделки (п. 2 ст. 173.1). -/
  knewMissingFor : List Party := []
  consequence : Consequence := .article173_1
  judgment : Option (Judgment Key Party) := none
  costs : Option (Costs Key Party) := none

structure Case (Key Party Item : Type) extends Conditions Key Party where
  ledger : File Key Party Item

inductive Problem where
  | core (why : Issue) | notCession | groupMembership | identityEvidence | adverseJudgment
  | specialRule | costEvidence | incompatibleClaim
  deriving DecidableEq

structure Review (Party : Type) where
  lawForbids : Bool
  required : List Party
  missingAtTransfer : List Party
  missingAtReview : List Party
  approvalEffect : ApprovalEffect
  /-- Нарушение действительного обязательства цедента перед должником
  при совершении сделки. Само по себе это ещё не устанавливает убытки. -/
  covenantBroken : Bool
  unpaidAdvance : Nat
  deriving DecidableEq

def Review.approvalsAndCovenantsMet (r : Review Party) := !r.lawForbids && r.missingAtTransfer.isEmpty && !r.covenantBroken

def Assent.matches [DecidableEq Key] [DecidableEq Party] (e : Assent Key Party) (p : Proposal Key Party)
    (who : Party) (cut : Moment) :=
  e.deal == p.id && e.move == p.move && e.givenBy == who && !cut.before e.effective

private def Case.approved [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item) (who : Party) (cut : Moment) :=
  let p := c.ledger.proposal
  (who == p.move.debtor && p.consent.any (fun x => x.deal == p.id && x.debtor == who &&
    x.toParty == p.move.toParty && !cut.before x.effective)) || c.assents.any (fun e => e.matches p who cut)

private def Case.required [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item) : Except Problem (List Party) := do
  let p := c.ledger.proposal
  let m := p.move
  let mut voters := []
  match c.group with
  | .individual => pure ()
  | .partnership members | .solidary members _ =>
    let unique := members.eraseDups
    if unique.length < 2 || !unique.contains m.fromParty || unique.contains m.toParty then throw .groupMembership
    let others := unique.filter (· != m.fromParty)
    match c.group with
    | .partnership _ => voters := others
    | .solidary _ agreement =>
      if unique.contains m.debtor then throw .groupMembership
      let terms := agreement.filter (fun a => a.right == m.right && a.binding && !m.effective.before a.effective)
      match terms.map Arrangement.voters with
      | none | some .everyoneElse => voters := others
      | some .free => pure ()
      | some (.only named) =>
        if named.any (fun person => !others.contains person) then throw .groupMembership
        voters := named.eraseDups
    | .individual => pure ()
  if c.identity = .essential || c.ledger.terms.absentStatutoryConsent.isSome then voters := m.debtor :: voters
  if c.identity = .unresolved && !voters.contains m.debtor && !c.approved m.debtor m.effective then throw .identityEvidence
  return voters.eraseDups

private def Case.advanceBalance [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (unit : Key) (amount : Nat) : Except Problem Nat := do
  let f := c.ledger
  let p := f.proposal
  if c.assents.any (fun e => e.waivesAdvance && e.matches p p.move.debtor p.move.effective) then return 0
  let mut prepaid := 0
  if let some costs := c.costs then
    if costs.currency = unit then prepaid := costs.fromOldAtOpening+costs.fromNewAtOpening
    let rows ← (rowsThrough p.id f.opening p.move.effective costs.entries f.opensBeforeEntries).mapError Problem.core
    for r in rows do
      if let .reimbursed payer dest currency qty := r.event then
        if currency = unit && dest = p.move.debtor && (payer = p.move.fromParty || payer = p.move.toParty) &&
            r.time.before p.move.effective then prepaid := prepaid+qty
  return amount-prepaid

def Case.review [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (asOf : Moment) : Except Problem (Review Party) := do
  let f := c.ledger
  let p := f.proposal
  let m := p.move
  unless p.route matches .agreement .. do throw .notCession
  if m.right != f.claim.id || m.debtor != f.claim.debtor || m.fromParty != f.claim.creditor || m.fromParty = m.toParty then throw .incompatibleClaim
  if asOf.before m.effective then throw (.core .chronology)
  if f.completeThrough.before asOf then throw (.core .incompleteHistory)
  let required ← c.required
  let atMove := required.filter (fun who => !c.approved who m.effective)
  let missing := required.filter (fun who => !c.approved who asOf)
  let judgment := c.judgment.filter (fun j => j.deal == p.id && j.move == m && !asOf.before j.effective)
  let judged := judgment.any (fun j => atMove.contains j.claimant && !c.approved j.claimant j.effective &&
    !j.effective.before m.effective && c.knewMissingFor.contains j.claimant)
  if judgment.isSome && (!judged || c.consequence != .article173_1) then throw .adverseJudgment
  let effect ← if judged then pure ApprovalEffect.annulled else if atMove.isEmpty then pure .ordinary else
    match c.consequence with
    | .noTransfer => pure .barsTransfer
    | .requiresSpecialRule => if missing.isEmpty then pure .ordinary else throw .specialRule
    | .article173_1 => pure (if missing.any c.knewMissingFor.contains then .challengeable else .ordinary)
  let advance ← match c.covenant with | .advance unit n => c.advanceBalance unit n | _ => pure 0
  let restricted := f.terms.contractualRestriction || c.identity == .declaredOnly || c.covenant == .prohibition
  let mut partialRestriction := false
  if f.scope.partialAssignmentRestricted then
    let probe := {f with proposal := {p with route := .agreement false false}}
    let prior ← probe.onTransfer |>.mapError Problem.core
    let portion ← (f.scope.principal.resolve prior.remaining).mapError Problem.core
    partialRestriction := 0 < portion && portion < prior.remaining
  let broken := p.route.established && ((restricted || partialRestriction) && !c.approved m.debtor m.effective || advance > 0)
  return ⟨f.terms.assignmentForbidden || f.claim.character != .ordinary,required,atMove,missing,effect,broken,advance⟩

/-- Единая выписка по уступленной доле с оценкой доказательств на asOf.
До момента уступки состав согласий не влияет на остаток у кредитора. -/
def Case.fileThrough [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem (File Key Party Item) := do
  let f := c.ledger
  let p := f.proposal
  if asOf.before cut || cut.before f.opening || !f.includesMove p.move.effective then throw (.core .chronology)
  if f.completeThrough.before cut then throw (.core .incompleteHistory)
  unless p.route matches .agreement .. do throw .notCession
  if cut.before p.move.effective || !p.route.established || f.claim.character != .ordinary || f.terms.assignmentForbidden then
    return {f with completeThrough := cut}
  let probe := {f with proposal := {p with route := .agreement false false}}
  if (← probe.onTransfer |>.mapError Problem.core).remaining = 0 then return {f with completeThrough := cut}
  let r ← c.review asOf
  let consent := (c.assents.find? (fun a => a.matches p p.move.debtor p.move.effective)).map
    (fun a => Consent.mk p.id p.move.debtor p.move.toParty a.effective)
  let terms := {f.terms with contractualRestriction := f.terms.contractualRestriction ||
    c.identity == .declaredOnly || c.covenant == .prohibition}
  let proposal := {p with consent := consent.orElse (fun _ => p.consent),approvalEffect := r.approvalEffect,
                          outstandingCondition := r.unpaidAdvance > 0}
  return {f with proposal,terms,completeThrough := cut}

end Obligations.ClaimTransfer.Admission
