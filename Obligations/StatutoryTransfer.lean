import Obligations.TransferDocuments

/-! Сарбаш, гл. 4, § 6, с. 222–224. Один юридический факт по конкретному
требованию. Дата перехода и дата установления факта могут различаться.
Полученный File используется для тех же платежей, уведомлений и возражений. -/
namespace Obligations.ClaimTransfer.Statutory
open Surety (Moment)
variable {Key Party Item : Type}

inductive Problem where
  | account (why : Issue) | chronology | successionEvidence | identifySuccessors | successionRegime | allocation | courtEvidence
  | receiptEvidence | conflictingReceipts | wrongInstrument | differentRight | legalBasis | conflictingRules
  | surety (why : Surety.Issue) | sale (why : PaymentAllocation.Unresolved)
  deriving DecidableEq

/-- Когда стало установлено положительное или отрицательное обстоятельство.
Для наследства речь о принятии именно этим наследником, включая фактическое. -/
inductive Evidence where | pending | decided (result : Bool) (known : Moment)
  deriving DecidableEq

def Evidence.atTime (e : Evidence) (asOf : Moment) : Option Bool :=
  match e with
  | .pending => none
  | .decided b time => if asOf.before time then none else some b

inductive Reorganization where | merger | accession | division | spinoff | conversion
  deriving DecidableEq

inductive JudicialBasis (Key : Type) where
  | pledgedRight (methodAgreed pledgeeRequested : Bool)
  | other (statute : Key)
  | noAuthority
  deriving DecidableEq

inductive Funding where
  | insurance (propertyCover sameLossAndLiableParty exclusion intentionalHarm : Bool)
  | surety (coveredDebt : Bool)
  | thirdPartyPledger (collateralForDebt : Bool)
  | thirdParty (statutoryInternalBasis : Bool)
  | indemnity (wrongfulActCausedSameLoss : Bool)
  deriving DecidableEq

def Funding.kind : Funding → StatutoryEvent
  | .insurance .. => .insurancePayment | .surety _ => .suretyPayment
  | .thirdPartyPledger _ => .pledgerPayment | .thirdParty _ => .thirdPartyPayment
  | .indemnity _ => .indemnityPayment

def Funding.applies : Funding → Bool
  | .insurance property same excludes intent => property && same && (!excludes || intent)
  | .surety b | .thirdPartyPledger b | .thirdParty b | .indemnity b => b

theorem intentionalLoss (excluded : Bool) :
    (Funding.insurance true true excluded true).applies = true := by cases excluded <;> rfl

inductive Basis (Key : Type) where
  | inheritance (accepted : Evidence) (portionOfThisClaim : Portion)
  | reorganization (form : Reorganization) (registered : Evidence) (allocated : Option Portion)
  | judicial (authority : JudicialBasis Key) (operativeOrder : Evidence) (awarded : Portion)
  | performance (kind : Funding) (instrument : Key)
  | otherLaw (statute : Key) (trigger : Evidence) (portion : Portion)
  deriving DecidableEq

def Basis.kind : Basis Key → StatutoryEvent
  | .inheritance .. | .reorganization .. => .succession
  | .judicial .. => .courtOrder | .performance cause _ => cause.kind | .otherLaw .. => .other

def Basis.predecessorEnds : Basis Key → Bool
  | .inheritance .. | .reorganization .merger .. | .reorganization .accession .. | .reorganization .division .. => true
  | _ => false

/-- Отдельное положение ст. 388–390. Требование к форме договора и
необходимость регистрации перехода проверяются самостоятельно. -/
inductive Rule where
  | admissibility | futureClaim | agreementForm | registration | timeByContract | turnOverCollections | sellerWarranty
  deriving DecidableEq

inductive Source (Key : Type) where | code (article : Key) | otherStatute (citation : Key) | nature (reason : Key)
  deriving DecidableEq

structure Departure (Key : Type) where
  rule : Rule
  source : Source Key
  /-- Установлено специальное регулирование. Если false, исключено
  применение именно рассматриваемого положения. -/
  hasReplacement : Bool
  /-- По специальному условию действительности или регистрации установлен
  его исход для рассматриваемого права. -/
  satisfied : Evidence := .pending
  deriving DecidableEq

inductive Application (Key : Type) where
  | ordinary | natureOfTransfer | excluded (why : Source Key) | special (why : Source Key)
  deriving DecidableEq

def Basis.application [DecidableEq Key] (basis : Basis Key) (rule : Rule)
    (departures : List (Departure Key)) : Except Problem (Application Key) := do
  match (departures.filter (·.rule == rule)).eraseDups with
  | [one] => return if one.hasReplacement then .special one.source else .excluded one.source
  | [] => pure ()
  | _ => throw .conflictingRules
  if rule = .agreementForm || rule = .timeByContract || rule = .sellerWarranty then return .natureOfTransfer
  if rule = .turnOverCollections then
    match basis with
    | .inheritance .. => return .natureOfTransfer
    | .reorganization form .. => if form != .spinoff then return .natureOfTransfer
    | _ => pure ()
  return .ordinary

/-- Одна состоявшаяся выплата по указанному основанию. beneficiary —
лицо, в пользу которого принято исполнение, в том числе через представителя.
amountForRight — установленная часть именно по этому требованию. -/
structure Credit (Key Party Item : Type) where
  id : Key
  deal : Key
  right : Key
  instrument : Key
  payer : Party
  beneficiary : Party
  item : Item
  credited : Moment
  gross : Nat
  amountForRight : Option Nat
  deriving DecidableEq

structure Receipts (Key Party Item : Type) where
  entries : List (Credit Key Party Item) := []
  /-- Последняя отметка, до которой известны все зачисления по этому делу. -/
  completeThrough : Option Moment := none
  /-- Дата установления полноты, если выписка получена позднее операций. -/
  establishedOn : Option Moment := none

structure Case (Key Party Item : Type) where
  /-- Указаны требование, участники и дата исследуемого перехода.
  Основание и объём ниже определяются заново по юридическому факту. -/
  ledger : File Key Party Item
  basis : Basis Key
  receipts : Receipts Key Party Item := {}
  departures : List (Departure Key) := []

/-- Отбираем транш на юридическую дату события. Оплата в другой момент
образует собственное событие. Совпавшие копии выписки учитываются один раз. -/
def Receipts.principal [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (r : Receipts Key Party Item) (p : Proposal Key Party) (instrument : Key) (item : Item) (asOf : Moment) :
    Except Problem Nat := do
  let m := p.move
  if !r.completeThrough.any (fun t => !t.before m.effective) || r.establishedOn.any asOf.before then throw .receiptEvidence
  let records := (r.entries.filter (fun x => x.deal = p.id && x.right = m.right &&
    x.instrument = instrument && !asOf.before x.credited)).eraseDups
  let mut total := 0
  for x in records do
    if x.credited != m.effective then continue
    if records.any (fun y => y.id = x.id && y != x) then throw .conflictingReceipts
    if x.payer != m.toParty || x.beneficiary != m.fromParty || x.item != item || x.gross = 0 then continue
    let some n := x.amountForRight | throw .allocation
    if n > x.gross then throw .allocation
    total := total+n
  return total

private def proven (record : Evidence) (effective asOf : Moment) (missing : Problem) : Except Problem Bool := do
  if let .decided true known := record then
    if known.before effective then throw .chronology
  let some answer := record.atTime asOf | throw missing
  return answer

def statutoryScope (part : Portion) (limitation : PartialRule) : Scope :=
  {principal := part,statute := if limitation = .prohibits then .prohibits else .permits}

/-- На денежное требование без особого запрета переходит меньшая из
выплаты по данному основанию и непогашенной части исходного долга. -/
theorem fundedAmount (paid balance : Nat) (consent : Bool) :
    (statutoryScope (.amount paid) .ordinary).divide balance true consent =
      .ok ⟨min paid balance,false⟩ := by
  simp [statutoryScope,Scope.divide,Portion.resolve,bind,Except.bind,pure,Except.pure]

private def Case.portion [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (asOf : Moment) : Except Problem (Option Portion) := do
  let p := c.ledger.proposal
  let t := p.move.effective
  match c.basis with
  | .inheritance accepted part =>
    if ← proven accepted t asOf .successionEvidence then return some part else throw .identifySuccessors
  | .reorganization form registration allocated =>
    if form = .conversion then return none
    unless ← proven registration t asOf .successionEvidence do return none
    match form with
    | .merger | .accession => return some .whole
    | _ => match allocated with | some part => return some part | none => throw .allocation
  | .judicial power order part =>
    match power with
    | .noAuthority => return none
    | .pledgedRight agreed requested => if !agreed || !requested then return none
    | .other _ => pure ()
    if ← proven order t asOf .courtEvidence then return some part else return none
  | .performance cause instrument =>
    if !cause.applies || p.move.toParty = p.move.debtor then return none
    let n ← c.receipts.principal p instrument c.ledger.claim.item asOf
    if n = 0 then return none else return some (.amount n)
  | .otherLaw _ facts part =>
    if ← proven facts t asOf .legalBasis then return some part else return none

private def Case.specialConditions [DecidableEq Key] (c : Case Key Party Item) (asOf : Moment) : Except Problem Bool := do
  let mut missing := none
  for rule in [Rule.admissibility,.registration] do
    match c.basis.application rule c.departures with
    | .ok (.special _) =>
      let answer := (c.departures.find? (·.rule == rule)).bind (fun d => d.satisfied.atTime asOf)
      match answer with
      | some false => return false
      | none => missing := some .legalBasis
      | some true => pure ()
    | .error e => missing := some e
    | _ => pure ()
  if let some e := missing then throw e
  return true

/-- Остаток исходного требования перед предполагаемым переходом. -/
def priorPrincipal [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item) :
    Except Problem Nat := do
  let p := f.proposal
  let probe := {f with proposal := {id := p.id,move := p.move,route := .byLaw .other false}}
  return (← probe.onTransfer |>.mapError Problem.account).remaining

private def Case.prepare [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem {f : File Key Party Item // f.claim = c.ledger.claim} := do
  let f := c.ledger
  let p := f.proposal
  let m := p.move
  if asOf.before cut || cut.before f.opening || !f.includesMove m.effective then throw .chronology
  if f.completeThrough.before cut then throw (.account .incompleteHistory)
  if m.right != f.claim.id || m.fromParty != f.claim.creditor || m.debtor != f.claim.debtor then throw .differentRight
  let eligible ← if cut.before m.effective then pure none else do
    let before ← priorPrincipal f
    if before = 0 then pure none else do
      if f.claim.character != .ordinary then
        if c.basis.predecessorEnds then throw .successionRegime else pure none
      else
        match c.portion asOf, c.specialConditions asOf with
        | .ok none, _ => pure none
        | _, .ok false => if c.basis.predecessorEnds then throw .identifySuccessors else pure none
        | .ok (some part), .ok true => do
          if c.basis.predecessorEnds && (← part.resolve before |>.mapError Problem.account) != before then
            throw .identifySuccessors
          if c.basis.predecessorEnds && m.fromParty = m.toParty then throw .differentRight
          pure (some part)
        | .error e, _ | _, .error e => throw e
  let mut payments := f.payments
  if eligible.isSome && c.basis.predecessorEnds then
    for row in payments do
      if row.right = m.right && !row.time.before m.effective && !cut.before row.time then
        let toFormer := match row.event with
          | .pay r | .payAllocated r _ | .paidForDebtor r | .protectedAtOther _ r _ => r.recipient == m.fromParty
          | .forward _ r => r.payer == m.fromParty
        if toFormer then throw (.account .wrongReceipt)
  if !cut.before m.effective then
    if let .performance cause instrument := c.basis then
      let independent := match cause with
        | .thirdParty statutory => !statutory || m.toParty = m.debtor
        | .thirdPartyPledger valid => valid && m.toParty = m.debtor
        | _ => false
      if independent then
        let paid ← c.receipts.principal p instrument f.claim.item asOf
        if paid > 0 then
          let r : Payment Party Item := ⟨m.toParty,m.fromParty,f.claim.item,paid,false⟩
          let e := if m.toParty = m.debtor then Posting.pay r else Posting.paidForDebtor r
          payments := ⟨m.right,p.id,m.effective,e⟩ :: payments
  let transfer : Proposal Key Party := {id := p.id,move := m,route := .byLaw c.basis.kind eligible.isSome,consent := p.consent}
  let scope := statutoryScope (eligible.getD .whole) f.scope.statute
  let statutoryTurnover := match c.basis.application .turnOverCollections c.departures with
    | .ok .ordinary => StatutoryTurnover.applies
    | .ok (.special _) => .specialRule
    | .error _ => .conflict
    | _ => .excluded
  return ⟨{f with proposal := transfer,scope,payments,completeThrough := cut,statutoryTurnover},rfl⟩

/-- cut — дата состояния права, asOf — дата оценки доказательств.
Дата применения результата ограничена горизонтом проверенной выписки. -/
def Case.fileThrough [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem (File Key Party Item) :=
  (c.prepare cut asOf).map Subtype.val

def Case.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem (Account Key Party c.ledger.claim.quantity) := do
  let ⟨f,same⟩ ← c.prepare cut asOf
  let s ← (f.atTime cut).mapError Problem.account
  return (congrArg Claim.quantity same) ▸ s

def Case.turnover [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) (perform : Item → Nat → Act) : Except Problem (Option (Obligation Party Act)) := do
  let f ← c.fileThrough cut asOf
  let s ← (f.atTime cut).mapError Problem.account
  if s.toForward = 0 then return none
  match f.statutoryTurnover with
  | .conflict => throw .conflictingRules
  | .specialRule | .unexamined => throw .legalBasis
  | _ => return s.forwardDuty f perform

/-- Для нового перехода именно оставшейся у первоначального кредитора
части. Дата открытия и объём взяты из предыдущей выписки; новые проводки
после разделения должны определять, в счёт какой части они совершены. -/
def Case.retainedAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Problem (Claim Key Party Item) := do
  let s ← c.atTime cut asOf
  return {c.ledger.claim with quantity := if s.finding.passes then s.retained else s.remaining}

/-- Продолжить историю оставшейся доли. Для следующего транша учитываются
свои платежи и сообщения. Первую выписку по уже перешедшей доле можно
вести дальше отдельно с отнесёнными на неё операциями. -/
def Case.nextOnRetained [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) (next : Proposal Key Party) (basis : Basis Key) (receipts : Receipts Key Party Item := {}) :
    Except Problem (Case Key Party Item) := do
  if !cut.before next.move.effective || cut.before c.ledger.proposal.move.effective then throw .chronology
  let claim ← c.retainedAt cut asOf
  if next.id = c.ledger.proposal.id || next.move.right != claim.id || next.move.fromParty != claim.creditor ||
      next.move.debtor != claim.debtor then throw .differentRight
  let f : File Key Party Item := {
    claim,opening := cut,completeThrough := c.ledger.completeThrough,proposal := next,terms := c.ledger.terms}
  return ⟨f,basis,receipts,[]⟩

/-- У двух раздельных продолжений после состоявшегося разделения сохранена
общая сумма исходного долга, включая исполнения до и после разделения. -/
theorem successiveBalances (original : Account Key Party face)
    (retained : Account Key Party original.retained) (acquired : Account Key Party original.holderBalance) :
    retained.remaining + acquired.remaining + retained.discharged + acquired.discharged + original.discharged = face := by
  have first := bothSharesAccounted original
  have left := retained.balanced
  have right := acquired.balanced
  omega

end Obligations.ClaimTransfer.Statutory
