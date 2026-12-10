import Obligations.GuaranteeAssignment
import Obligations.GuaranteePresentation
import Obligations.SecurityPayment

/-! Сарбаш, гл. 4, §§ 1–2, с. 208–215. Один предполагаемый переход всего
остатка существующего требования. Сначала устанавливается принадлежность
права, затем отдельно оценивается исполнение конкретному получателю. -/
namespace Obligations.ClaimTransfer
open Surety (Moment)
open IndependentGuarantee
variable {Key Party Item Act : Type}

inductive Character where
  | ordinary | maintenance | lifeOrHealth | otherInseparable
  deriving DecidableEq

structure Claim (Key Party Item : Type) where
  id : Key
  debtor : Party
  creditor : Party
  item : Item
  quantity : Nat
  monetary : Bool
  character : Character := .ordinary

def Claim.ofAccount (a : SecurityPayment.DebtAccount Key Party) (character : Character) : Claim Key Party (SecurityPayment.Asset Key) :=
  ⟨a.debt.id,a.debt.debtor,a.debt.creditor,a.debt.asset,a.remaining,
    match a.debt.asset with | .money _ => true | _ => false,character⟩

def Claim.duty (c : Claim Key Party Item) (holder : Party) (remaining : Nat) (deliver : Item → Nat → Act) :=
  Money.paymentDuty c.debtor holder (deliver c.item) remaining

theorem openingDutyAgrees (a : SecurityPayment.DebtAccount Key Party) (character : Character) :
    let c := Claim.ofAccount a character
    c.duty c.creditor c.quantity SecurityPayment.Delivery.mk = a.claim := rfl

inductive StatutoryEvent where
  | succession | suretyPayment | courtOrder | other
  | pledgerPayment | insurancePayment | thirdPartyPayment | indemnityPayment
  deriving DecidableEq
inductive Route where
  | agreement (assignorAssented assigneeAssented : Bool)
  | executionSale (procedureCompleted : Bool)
  | insolvencySale (procedureCompleted : Bool)
  | byLaw (event : StatutoryEvent) (requirementsMet : Bool)
  deriving DecidableEq

def Route.established : Route → Bool
  | .agreement a b => a && b
  | .executionSale b | .insolvencySale b | .byLaw _ b => b

/-- Дата действительного согласия на данную сделку. -/
structure Consent (Key Party : Type) where
  deal : Key
  debtor : Party
  toParty : Party
  effective : Moment
  deriving DecidableEq

inductive Edition where | book2016 | sinceJune2018 deriving DecidableEq
inductive Ground where | former382 | nonmoney388 | abuse | statutoryApproval | invalidContractTransfer deriving DecidableEq
inductive ConsentEffect where | noTransfer | needsQualification deriving DecidableEq

inductive BurdenTitle where | unresolved | stayed | passed deriving DecidableEq
inductive DestinationChange where | ordinary | disputed | substantial (title : BurdenTitle)
  deriving DecidableEq

/-- Результат проверки необходимых по закону согласий. Для оспоримой
сделки отдельно устанавливаются основания для иска и его исход. -/
inductive ApprovalEffect where | ordinary | barsTransfer | challengeable | annulled
  deriving DecidableEq

/-- Квалификация конкретного требования по ст. 413 ГК РФ. Для
исключения указывается применимое правило или свойство обязательства. -/
inductive IdentityRule where
  | ordinary | byStatute (citation : String) | byNature (reason : String) | unresolved
  deriving DecidableEq

structure Terms where
  edition : Edition := .book2016
  contractualRestriction : Bool := false
  /-- Последствие именно применимого специального закона для этой сделки. -/
  absentStatutoryConsent : Option ConsentEffect := none
  /-- Для этой категории требований закон прямо запрещает договорную уступку. -/
  assignmentForbidden : Bool := false
  onIdentity : IdentityRule := .ordinary
  deriving DecidableEq

inductive FormBarrier where | invalid | notConcluded deriving DecidableEq

structure Proposal (Key Party : Type) where
  id : Key
  move : Cession.Move Key Party
  route : Route
  consent : Option (Consent Key Party) := none
  knewOrShouldKnow : Bool := false
  jointIntentToHarm : Bool := false
  /-- По данному основанию уже установлен итог иска должника. В этой
  оценке последствий недействительность действует с совершения сделки. -/
  annulledOnDebtorSuit : Bool := false
  approvalEffect : ApprovalEffect := .ordinary
  destination : DestinationChange := .ordinary
  /-- Установлено самостоятельное нарушение условия о предварительном
  возмещении расходов даже при согласии на саму перемену кредитора. -/
  outstandingCondition : Bool := false
  formBarrier : Option FormBarrier := none
  /-- Установленная недействительность распоряжения в составе передачи договора. -/
  invalidWithContract : Bool := false
  deriving DecidableEq

def Proposal.consented [DecidableEq Key] [DecidableEq Party] (p : Proposal Key Party) : Bool :=
  p.consent.any fun c => c.deal = p.id && c.debtor = p.move.debtor &&
    c.toParty = p.move.toParty && !p.move.effective.before c.effective

inductive Issue where
  | specialLaw | merger | courtGround | incompleteHistory | chronology
  | conflict | ambiguousOrder | noticeEvidence | wrongReceipt | unsupportedRemittance
  | invalidScope | fractionalUnit | divisibilityEvidence | burdenEvidence | burdensomeTitle
  | paymentAllocation | partialTitle
  | notSuccessive
  deriving DecidableEq
inductive Finding where
  | beforeTransfer | wrongRight | noExistingBalance | personal | noEvent | lawProhibits
  | defectiveForm (why : FormBarrier)
  | passed | challengeable (why : Ground) | annulled (why : Ground) | noShareTransferred
  deriving DecidableEq

def Finding.passes : Finding → Bool
  | .passed | .challengeable _ => true
  | _ => false

def Finding.protectsAssignorNotice : Finding → Bool
  | .annulled _ | .defectiveForm _ => true
  | _ => false

def Proposal.atTime [DecidableEq Key] [DecidableEq Party]
    (p : Proposal Key Party) (c : Claim Key Party Item) (t : Terms) (atTime : Moment) :
    Except Issue Finding := do
  let m := p.move
  if atTime.before m.effective then return .beforeTransfer
  if m.right != c.id || m.debtor != c.debtor || m.fromParty != c.creditor || m.fromParty = m.toParty then return .wrongRight
  if c.quantity = 0 then return .noExistingBalance
  if c.character != .ordinary then return .personal
  if !p.route.established then return .noEvent
  if p.route matches .agreement .. then
    if p.invalidWithContract then return .annulled .invalidContractTransfer
    if t.assignmentForbidden || p.approvalEffect = .barsTransfer then return .lawProhibits
    if p.approvalEffect = .annulled then return .annulled .statutoryApproval
    if let some why := p.formBarrier then return .defectiveForm why
  if let some consequence := t.absentStatutoryConsent then
    if !p.consented then
      match consequence with | .noTransfer => return .lawProhibits | .needsQualification => throw .specialLaw
  let mut ground : Option Ground := none
  if let .agreement .. := p.route then
    if (t.contractualRestriction && !p.consented) || p.outstandingCondition then
      if p.jointIntentToHarm then ground := some .abuse
      else if !c.monetary && p.knewOrShouldKnow then
        ground := some (if t.edition = .book2016 then .former382 else .nonmoney388)
  if let some g := ground then
    if p.annulledOnDebtorSuit then return .annulled g
    return .challengeable g
  if p.annulledOnDebtorSuit then throw .courtGround
  if (p.route matches .agreement ..) && p.approvalEffect = .challengeable then return .challengeable .statutoryApproval
  return .passed

/-- Даже согласие всех участников или продажа на торгах не позволяют передать
само право, неразрывно связанное с личностью. Проверка относится к праву
на содержание или возмещение вреда, юридическая природа которого установлена. -/
theorem personalRightStays [DecidableEq Key] [DecidableEq Party] (p : Proposal Key Party)
    (c : Claim Key Party Item) (t : Terms) (atTime : Moment) (personal : c.character ≠ .ordinary)
    (finding : Finding) (result : p.atTime c t atTime = .ok finding) : finding.passes = false := by
  unfold Proposal.atTime at result
  simp [personal] at result
  split at result <;> try (cases result; rfl)
  split at result <;> try (cases result; rfl)
  split at result <;> cases result <;> rfl

structure Notice (Key Party : Type) where
  deal : Key
  right : Key
  sender : Party
  addressedTo : Party
  namedCreditor : Party
  identifiesScope : Bool
  form : IndependentGuarantee.Presentation.Form
  sent : Moment
  delivery : IndependentGuarantee.Presentation.Delivery
  reportsCompletedTransfer : Bool := true
  /-- Заранее сообщённый момент перехода однозначно определим из текста. -/
  clearFutureDate : Bool := false
  /-- После требования подтверждение представлено либо доказан момент,
  с которого должник вправе исполнить цеденту ввиду его отсутствия. -/
  confirmed : Option Moment := none
  mayPayOldAgain : Option Moment := none

private def reached (time : Option Moment) (atTime : Moment) :=
  time.any (fun x => !atTime.before x)

inductive NoticeState where | absent | effective | waitingForProof | oldAgain | uncertain deriving DecidableEq

inductive ProofKind where | assignorConfirmation | agreement | statutoryEvent | otherDocument
  deriving DecidableEq

/-- Документ предъявлен должнику и относится к конкретному звену. Для
подтверждения цедента проверяется автор, для иных документов — установленная
доказательственная сила (в том числе волеизъявления по договору уступки). -/
structure TransferProof (Key Party : Type) where
  deal : Key
  right : Key
  fromParty : Party
  toParty : Party
  presentedTo : Party
  issuer : Party
  kind : ProofKind
  received : Moment
  establishesTransfer : Bool
  deriving DecidableEq

def TransferProof.supports [DecidableEq Key] [DecidableEq Party] (e : TransferProof Key Party)
    (p : Proposal Key Party) (cut : Moment) : Bool :=
  e.deal = p.id && e.right = p.move.right && e.fromParty = p.move.fromParty && e.toParty = p.move.toParty &&
    e.presentedTo = p.move.debtor && !cut.before e.received && e.establishesTransfer &&
    (e.kind != .assignorConfirmation || e.issuer = p.move.fromParty)

def Notice.state [DecidableEq Key] [DecidableEq Party] (n : Notice Key Party) (p : Proposal Key Party)
    (cut : Moment) : Except Issue NoticeState := do
  let m := p.move
  if n.deal != p.id || n.right != m.right || n.addressedTo != m.debtor || n.namedCreditor != m.toParty ||
      (n.sender != m.fromParty && n.sender != m.toParty) || !n.identifiesScope ||
      (n.form != .signedPaper && n.form != .authenticatedElectronic) || cut.before n.sent ||
      cut.before m.effective then return .absent
  match n.delivery with
  | .notDelivered => return .absent
  | .unproved => return .uncertain
  | .received delivered | .deemed delivered =>
    if delivered.before n.sent then throw .chronology
    if cut.before delivered || ((!n.reportsCompletedTransfer || delivered.before m.effective) && !n.clearFutureDate) then return .absent
    if n.sender = m.fromParty || reached n.confirmed cut then return .effective
    if reached n.mayPayOldAgain cut then return .oldAgain
    return .waitingForProof

structure NoticeResult where
  state : NoticeState := .absent
  elapsed : Bool := false
  deriving DecidableEq

private def NoticeResult.combine (a b : NoticeResult) : NoticeResult :=
  let either := fun state => a.state == state || b.state == state
  let state := if either .effective then .effective else if either .oldAgain then .oldAgain
               else if either .waitingForProof then .waitingForProof else .absent
  ⟨state,a.elapsed || b.elapsed⟩

/-- При спорной доставке учитываются обе возможности. Несколько копий
одного письма не создают нескольких уведомлений о разных переходах. -/
def noticeResults [DecidableEq Key] [DecidableEq Party] (ns : List (Notice Key Party))
    (p : Proposal Key Party) (atTime : Moment) (proofs : List (TransferProof Key Party) := []) :
    Except Issue (List NoticeResult) := do
  let mut results : List NoticeResult := [{}]
  for n in ns do
    let actual ← n.state p atTime
    if actual = .absent then continue
    let possible ← if actual = .uncertain then ({n with delivery := .received atTime} : Notice Key Party).state p atTime
                   else pure actual
    let elapsed := possible != .absent && reached n.mayPayOldAgain atTime
    let delivered := results.map (fun x => x.combine ⟨possible,elapsed⟩)
    results := (if actual = .uncertain then results ++ delivered else delivered).eraseDups
  if proofs.any (·.supports p atTime) then
    results := (results.map fun x => if x.state = .absent then x else {x with state := .effective}).eraseDups
  return results

def noticeAt [DecidableEq Key] [DecidableEq Party] (ns : List (Notice Key Party))
    (p : Proposal Key Party) (atTime : Moment) (proofs : List (TransferProof Key Party) := []) : Except Issue NoticeState := do
  let states := ((← noticeResults ns p atTime proofs).map NoticeResult.state).eraseDups
  match states with | [only] => return only | _ => return .uncertain

def consistentNotice (choices : List Bool) : Except Issue Bool :=
  match choices.eraseDups with | [answer] => .ok answer | _ => .error .noticeEvidence

end Obligations.ClaimTransfer
