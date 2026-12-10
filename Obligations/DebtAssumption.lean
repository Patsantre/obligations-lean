import Obligations.AssignmentSettlement

/-! Сарбаш, гл. 4, § 12, с. 238–243. Состав соглашения, согласие
кредитора и юридический момент вступления нового должника. -/
namespace Obligations.DebtAssumption
open ClaimTransfer (ExerciseTerms)
open Surety (Moment)
open IndependentGuarantee.Presentation (Delivery)
variable {Key Party Item : Type}

structure Ref (Key Party : Type) where
  contract : Key
  debt : Key
  agreement : Key
  version : Key
  creditor : Party
  original : Party
  incoming : Party
  deriving DecidableEq

inductive Signers where | debtors | creditorAndIncoming | three deriving DecidableEq
inductive Clause where
  | ordinary | release | solidary | subsidiary
  /-- После толкования остаётся неясно, приняло ли лицо основной долг или поручилось. -/
  | assumptionOrSurety
  deriving DecidableEq

structure Business where
  creditor : Bool
  original : Bool
  incoming : Bool
  deriving DecidableEq

structure Agreement (Key Party : Type) where
  ref : Ref Key Party
  signers : Signers
  business : Business
  clause : Clause := .ordinary
  notBefore : Option Moment := none

structure Assent (Key Party : Type) where
  ref : Ref Key Party
  signer : Party
  /-- Юридически действующее волеизъявление об этой редакции, включая требуемую доставку. -/
  effective : Moment

inductive MessageKind where
  | completedTransfer | consentToThisDeal | declineRelease
  deriving DecidableEq

structure Message (Key Party : Type) where
  ref : Ref Key Party
  kind : MessageKind
  sender : Party
  recipient : Party
  sent : Moment
  delivery : Delivery
  /-- Когда содержание сообщения и результат доставки доступны для оценки. -/
  provedOn : Moment

structure Advance (Key Party : Type) where
  id : Key
  source : Key
  debt : Key
  creditor : Party
  original : Party
  /-- none означает согласие на любой выбор нового должника по указанному долгу. -/
  eligible : Option (List Party)
  effective : Moment
  through : Option Moment := none
  /-- Условие договора действует и связывает кредитора согласно условиям казуса. -/
  contractuallyBinding : Bool := true

structure Withdrawal (Key Party : Type) where
  mandate : Key
  sender : Party
  recipient : Party
  sent : Moment
  delivery : Delivery
  provedOn : Moment

structure Form (Key Party : Type) where
  ref : Ref Key Party
  facts : ClaimTransfer.Formality.FileFacts Key Party
  /-- Для трёхстороннего документа установлены все подписавшие именно этот экземпляр. -/
  instrumentParties : ClaimTransfer.Formality.Instrument Key Party → Option (List Party) := fun _ => none

structure Facts (Key Party : Type) where
  completeThrough : Moment
  assents : List (Assent Key Party) := []
  messages : List (Message Key Party) := []
  advance : List (Advance Key Party) := []
  withdrawals : List (Withdrawal Key Party) := []
  /-- При отсутствии досье форма для действия между сторонами уже установлена как надлежащая. -/
  form : Option (Form Key Party) := none

inductive Mode where | originalOnly | replacement | solidary | subsidiary deriving DecidableEq
inductive Finding where
  | notAgreed | noConsent | awaitingNotice | notBusiness | notYetEffective | surety
  | form (barrier : ClaimTransfer.FormBarrier) | transferred
  deriving DecidableEq
inductive Problem where
  | chronology | incomplete | parties | delivery | scope | evidence | qualification
  | exchange (why : ReciprocalPerformance.Issue)
  | interest (why : InterestForUse.Issue)
  | form (why : ClaimTransfer.Formality.Problem) | source (why : ClaimTransfer.Bargain.Problem)
  | ledger (why : ClaimTransfer.Issue) | surety (why : Surety.Issue) | wrongDebt | wrongReceipt | custody | internalAccount
  deriving DecidableEq

structure Decision where
  finding : Finding
  mode : Mode := .originalOnly
  agreed : Option Moment := none
  effective : Option Moment := none
  releaseDeclined : Bool := false
  deriving DecidableEq

private def earlier (a b : Moment) := if a.before b then a else b
private def earliest (xs : List Moment) := xs.foldl (fun best x => some (best.elim x (earlier x))) none

def Agreement.participants (a : Agreement Key Party) :=
  match a.signers with
  | .debtors => [a.ref.original,a.ref.incoming]
  | .creditorAndIncoming => [a.ref.creditor,a.ref.incoming]
  | .three => [a.ref.original,a.ref.incoming,a.ref.creditor]

private def Agreement.signed [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (f : Facts Key Party) (cut : Moment) : Option Moment := do
  let moments ← a.participants.mapM (fun p =>
    earliest ((f.assents.filter (fun s => s.ref == a.ref && s.signer == p && !cut.before s.effective)).map Assent.effective))
  moments.foldl (fun last t => some (last.elim t (ClaimTransfer.Future.later t))) none

/-- Нижняя граница неизвестной доставки позволяет игнорировать неопределённость,
если более ранняя надлежащая доставка того же сообщения уже доказана. -/
private structure Arrivals where
  confirmed : List Moment := []
  possible : List Moment := []

private def Arrivals.add (s : Arrivals) (sent : Moment) (delivery : Delivery) (proved cut asOf : Moment) :
    Except Problem Arrivals := do
  if cut.before sent || asOf.before sent then return s
  if asOf.before proved then return {s with possible := sent :: s.possible}
  if proved.before sent then throw .chronology
  match delivery with
  | .received t | .deemed t =>
    if t.before sent || proved.before t then throw .chronology
    return if cut.before t then s else {s with confirmed := t :: s.confirmed}
  | .notDelivered => return s
  | .unproved => return {s with possible := sent :: s.possible}

private def Arrivals.first (s : Arrivals) : Except Problem (Option Moment) :=
  let hit := earliest s.confirmed
  if s.possible.any (fun t => !hit.any (fun h => !t.before h)) then .error .delivery else .ok hit

def deliveryAt (sent : Moment) (result : Delivery) (proved cut asOf : Moment) : Except Problem (Option Moment) := do
  (← ({} : Arrivals).add sent result proved cut asOf).first

private def Agreement.arrivals [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (f : Facts Key Party) (kind : MessageKind) (agreed cut asOf : Moment) : Except Problem Arrivals := do
  let r := a.ref
  let mut out : Arrivals := {}
  for m in f.messages do
    if m.ref != r || m.kind != kind then continue
    let valid := match kind with
      | .completedTransfer => (m.sender == r.original || m.sender == r.incoming) && m.recipient == r.creditor
      | .consentToThisDeal => m.sender == r.creditor && (m.recipient == r.original || m.recipient == r.incoming)
      | .declineRelease => m.sender == r.original && m.recipient == r.creditor
    if valid && !m.sent.before agreed then out ← out.add m.sent m.delivery m.provedOn cut asOf
  return out

private def Advance.live [DecidableEq Key] [DecidableEq Party] (m : Advance Key Party) (r : Ref Key Party)
    (f : Facts Key Party) (signed asOf : Moment) : Except Problem Bool := do
  if m.source != r.contract || m.debt != r.debt || m.creditor != r.creditor || m.original != r.original ||
      !m.effective.before signed || m.through.any (·.before signed) || m.eligible.any (fun ps => !ps.contains r.incoming) then return false
  if m.contractuallyBinding then return true
  let reached := fun (recipient : Party) => do
    let mut arrivals : Arrivals := {}
    for w in f.withdrawals do
      if w.mandate == m.id && w.sender == r.creditor && w.recipient == recipient && !w.sent.before m.effective then
        arrivals ← arrivals.add w.sent w.delivery w.provedOn signed asOf
    pure (arrivals.confirmed.any (·.before signed),arrivals.possible.any (·.before signed))
  let (old,maybeOld) ← reached r.original
  let (newParty,maybeNew) ← reached r.incoming
  if old && newParty then return false
  if (old || maybeOld) && (newParty || maybeNew) then throw .delivery
  return true

private def Agreement.formReference [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (ref : ClaimTransfer.Formality.Reference Key Party) :=
  ref.identifies a.ref.contract a.ref.agreement a.ref.debt
    (if a.signers == .creditorAndIncoming then a.ref.creditor else a.ref.original) a.ref.incoming

private def Agreement.checkForm [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (form : Form Key Party) (agreed asOf : Moment) : Except Problem (Option ClaimTransfer.FormBarrier) := do
  if form.ref != a.ref || form.facts.agreed != agreed then throw Problem.scope
  if form.facts.publicity matches .specialRule then throw (.form .specialLaw)
  let review := fun (unknownIncluded : Bool) => do
    let instruments := form.facts.instruments.filter (fun i =>
      match form.instrumentParties i with
      | none => a.signers != .three || unknownIncluded
      | some who => a.participants.all who.contains)
    let facts := {form.facts with instruments}
    let result ← facts.reviewTransaction a.ref.contract a.formReference
      (fun x y => x != y && a.participants.contains x && a.participants.contains y) asOf
    pure result.status
  let certain ← (review false).mapError Problem.form
  if a.signers == .three then
    let possible ← (review true).mapError Problem.form
    if certain != possible && (certain.barrier.toOption != possible.barrier.toOption) then throw (.form .formEvidence)
  certain.barrier.mapError Problem.form

private def Agreement.arrangement (a : Agreement Key Party) : Except Problem (Finding × Mode) := do
  let business := a.business.creditor && a.business.original
  if a.signers == .creditorAndIncoming && !business then return (.notBusiness,.originalOnly)
  match a.clause with
  | .assumptionOrSurety =>
    if a.signers == .creditorAndIncoming && business && a.business.incoming then return (.surety,.originalOnly)
    throw .qualification
  | .subsidiary | .solidary =>
    if !business then return (.notBusiness,.originalOnly)
    return (.transferred,if a.clause == .solidary then .solidary else .subsidiary)
  | .release => return (.transferred,.replacement)
  | .ordinary => return (.transferred,if a.signers == .creditorAndIncoming then .solidary else .replacement)

private def Agreement.review [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (cut asOf : Moment) (statutoryExemption : Bool) : Except Problem Decision := do
  if asOf.before cut then throw .chronology
  if f.completeThrough.before asOf then throw .incomplete
  let r := a.ref
  if r.original == r.creditor || r.original == r.incoming || r.creditor == r.incoming then throw .parties
  let some signed := a.signed f cut | return {finding := .notAgreed}
  let pending := fun why => Decision.mk why .originalOnly (some signed) none false
  let (finding,mode) ← a.arrangement
  if finding != .transferred then return pending finding
  if let some form := f.form then
    if let some barrier ← a.checkForm form signed asOf then return pending (.form barrier)
  let mut start := signed
  if a.signers == .debtors && !statutoryExemption then
    let explicit ← a.arrivals f .consentToThisDeal signed cut asOf
    let mut hit := explicit
    let mut advance := false
    let mut uncertainAdvance := false
    for m in f.advance do
      match m.live r f signed asOf with
      | .ok valid => advance := advance || valid
      | .error .delivery => uncertainAdvance := true
      | .error why => throw why
    if advance || uncertainAdvance then
      let notes ← a.arrivals f .completedTransfer signed cut asOf
      if advance then hit := ⟨hit.confirmed ++ notes.confirmed,hit.possible ++ notes.possible⟩
      else hit := {hit with possible := hit.possible ++ notes.confirmed ++ notes.possible}
    let some time ← hit.first | do
      if !advance && uncertainAdvance then throw .delivery
      return pending (if advance then .awaitingNotice else .noConsent)
    start := time
  let effective := a.notBefore.elim start (ClaimTransfer.Future.later start)
  if cut.before effective then return pending .notYetEffective
  if a.signers == .creditorAndIncoming && mode == .replacement then
    let objections ← a.arrivals f .declineRelease signed cut asOf
    if (← objections.first).isSome then return ⟨.transferred,.solidary,some signed,some effective,true⟩
  return ⟨.transferred,mode,some signed,some effective,false⟩

def Agreement.decide [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (cut asOf : Moment) := a.review f cut asOf false

/-- Специальное основание перенайма без согласия арендодателя установлено
вызывающим расчётом. Волеизъявления арендаторов, форму и срок проверяем как обычно. -/
def Agreement.leaseWithoutConsent [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (cut asOf : Moment) : Except Problem Decision := do
  if a.signers != .debtors then throw .scope
  a.review f cut asOf true

/-- Публичность для конкретного третьего лица по общему правилу регистрации.
Сначала проверяется, состоялся ли перевод между его участниками. -/
def Agreement.registration [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (third : Party) (acquired asOf : Moment) (knowledge : ClaimTransfer.Formality.Knowledge) :
    Except Problem ClaimTransfer.Formality.Effect := do
  if third == a.ref.creditor || third == a.ref.original || third == a.ref.incoming then throw .scope
  if (← a.decide f acquired asOf).finding != .transferred then return .noTransfer
  let some form := f.form | throw .evidence
  (form.facts.registrationAt a.formReference acquired knowledge).mapError Problem.form

end Obligations.DebtAssumption
