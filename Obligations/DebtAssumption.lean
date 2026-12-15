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

def Agreement.signed [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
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

private def Agreement.withStart [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (signed cut asOf : Moment) (statutoryExemption : Bool) (next : Moment → Except Problem Decision) :
    Except Problem Decision := do
  let r := a.ref
  let pending := fun why => Decision.mk why .originalOnly (some signed) none false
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
  next start

private def Agreement.finish [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (signed cut asOf : Moment) (mode : Mode) (start : Moment) : Except Problem Decision := do
  let pending := fun why => Decision.mk why .originalOnly (some signed) none false
  let effective := a.notBefore.elim start (ClaimTransfer.Future.later start)
  if cut.before effective then return pending .notYetEffective
  if a.signers == .creditorAndIncoming && mode == .replacement then
    let objections ← a.arrivals f .declineRelease signed cut asOf
    if (← objections.first).isSome then return ⟨.transferred,.solidary,some signed,some effective,true⟩
  return ⟨.transferred,mode,some signed,some effective,false⟩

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
  a.withStart f signed cut asOf statutoryExemption (a.finish f signed cut asOf mode)

def Agreement.decide [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party) (f : Facts Key Party)
    (cut asOf : Moment) := a.review f cut asOf false

/-- Согласованная редакция с одной датой волеизъявлений всех участников. -/
def Agreement.simultaneous (a : Agreement K P) (signed : Moment) : List (Assent K P) :=
  a.participants.map (fun p => ⟨a.ref,p,signed⟩)

theorem Agreement.signed_simultaneous [DecidableEq K] [DecidableEq P] (a : Agreement K P)
    (f : Facts K P) (signed cut : Moment) (entries : f.assents = a.simultaneous signed)
    (oc : a.ref.original ≠ a.ref.creditor) (oi : a.ref.original ≠ a.ref.incoming)
    (ci : a.ref.creditor ≠ a.ref.incoming) :
    a.signed f cut = if cut.before signed then none else some signed := by
  have no {x y : P} (d : x ≠ y) : (x == y) = false := by simpa using d
  cases s : a.signers <;> cases t : cut.before signed <;>
    simp [Agreement.signed,entries,Agreement.simultaneous,Agreement.participants,s,t,oc,oi,ci,
      no oc,no oi,no ci,no (Ne.symm oc),no (Ne.symm oi),no (Ne.symm ci),earliest,earlier,ClaimTransfer.Future.later,
      bind,Option.bind,pure,Seq.seq,List.mapM,List.mapM.loop,List.filter,Option.elim]

/-- Согласие на конкретную сделку вручено первоначальному должнику в указанную дату. -/
def Agreement.directConsent (a : Agreement K P) (date : Moment) : Message K P :=
  ⟨a.ref,.consentToThisDeal,a.ref.creditor,a.ref.original,date,.received date,date⟩

/-- Независимый расчёт обычного соглашения без особых условий об ответственности. -/
def ordinaryOutcome (signers : Signers) (business : Business) (signed cut : Moment)
    (consent delay : Option Moment) : Decision := Id.run do
  if cut.before signed then return {finding := .notAgreed}
  let pending := fun why => Decision.mk why .originalOnly (some signed) none false
  if signers == .creditorAndIncoming && !(business.creditor && business.original) then
    return pending .notBusiness
  let mut start := signed
  if signers == .debtors then
    let some date := consent | return pending .noConsent
    if cut.before date then return pending .noConsent
    start := date
  let date := delay.elim start (ClaimTransfer.Future.later start)
  if cut.before date then return pending .notYetEffective
  return ⟨.transferred, if signers == .creditorAndIncoming then .solidary else .replacement,
    some signed,some date,false⟩

theorem Agreement.ordinary_decision [DecidableEq K] [DecidableEq P] (a : Agreement K P)
    (f : Facts K P) (signed cut known : Moment) (consent : Option Moment)
    (current : known.before cut = false) (covered : f.completeThrough.before known = false)
    (oc : a.ref.original ≠ a.ref.creditor) (oi : a.ref.original ≠ a.ref.incoming)
    (ci : a.ref.creditor ≠ a.ref.incoming) (clause : a.clause = .ordinary)
    (form : f.form = none) (advance : f.advance = [])
    (msgs : f.messages = (consent.map a.directConsent).toList)
    (entries : f.assents = a.simultaneous signed)
    (ordered : ∀ t, consent = some t → t.before signed = false) :
    a.decide f cut known = .ok (ordinaryOutcome a.signers a.business signed cut consent a.notBefore) := by
  have signatures := a.signed_simultaneous f signed cut entries oc oi ci
  have no {x y : P} (d : x ≠ y) : (x == y) = false := by simpa using d
  cases pending : cut.before signed
  case true =>
    simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
      ordinaryOutcome,Id.run,pure,Except.pure,bind,Except.bind]
  case false =>
    cases who : a.signers
    case debtors =>
      cases consent with
      | none =>
        simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
          ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
          Arrivals.first,earliest,pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop]
      | some stamp =>
        have seq := ordered stamp rfl
        have self : stamp.before stamp = false := by simp [Moment.before]
        by_cases arrived : cut.before stamp = true
        · simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
            ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
            Agreement.directConsent,Arrivals.add,arrived,seq,Arrivals.first,earliest,pure,Except.pure,
            bind,Except.bind,List.forIn,List.forIn.loop]
        · have visible : known.before stamp = false := by
            simp [Moment.before] at current arrived ⊢
            omega
          cases delayed : cut.before (a.notBefore.elim stamp (ClaimTransfer.Future.later stamp)) <;>
            simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
              ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
              Agreement.directConsent,Arrivals.add,arrived,visible,self,seq,Arrivals.first,earliest,
              pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop,delayed] <;> split <;> rfl
    case creditorAndIncoming =>
      cases bc : a.business.creditor <;> cases bo : a.business.original <;>
        cases delayed : cut.before (a.notBefore.elim signed (ClaimTransfer.Future.later signed)) <;>
        simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
          ordinaryOutcome,Id.run,who,Agreement.arrangement,bc,bo,clause,form,delayed,pure,Except.pure,bind,Except.bind] <;> split <;> rfl
    case three =>
      cases delayed : cut.before (a.notBefore.elim signed (ClaimTransfer.Future.later signed)) <;>
        simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
          ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,delayed,pure,Except.pure,bind,Except.bind] <;> split <;> rfl

/-- Для предварительного согласия отдельно проверяются соглашение должников и
доставка уведомления кредитору. В этом деле мандат охватывает любого нового
должника по названному долгу и действует в силу договора. -/
theorem Agreement.advance_decision [DecidableEq K] [DecidableEq P] (a : Agreement K P)
    (f : Facts K P) (signed cut known : Moment) (notice : Option Moment) (mandate : K) (granted : Moment)
    (who : a.signers = .debtors) (prior : granted.before signed = true)
    (current : known.before cut = false) (covered : f.completeThrough.before known = false)
    (oc : a.ref.original ≠ a.ref.creditor) (oi : a.ref.original ≠ a.ref.incoming)
    (ci : a.ref.creditor ≠ a.ref.incoming) (clause : a.clause = .ordinary) (form : f.form = none)
    (advance : f.advance = [⟨mandate,a.ref.contract,a.ref.debt,a.ref.creditor,a.ref.original,
      none,granted,none,true⟩])
    (msgs : f.messages = (notice.map (fun date => Message.mk a.ref .completedTransfer a.ref.incoming
      a.ref.creditor date (.received date) date)).toList)
    (entries : f.assents = a.simultaneous signed) (ordered : ∀ t, notice = some t → t.before signed = false) :
    let d := ordinaryOutcome .debtors a.business signed cut notice a.notBefore
    a.decide f cut known = .ok (if d.finding = .noConsent then {d with finding := .awaitingNotice} else d) := by
  have signatures := a.signed_simultaneous f signed cut entries oc oi ci
  have no {x y : P} (d : x ≠ y) : (x == y) = false := by simpa using d
  cases pending : cut.before signed
  case true =>
    simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
      ordinaryOutcome,Id.run,pure,Except.pure,bind,Except.bind]
  case false =>
    cases notice with
    | none =>
      simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
        ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
        Advance.live,Option.any,prior,Arrivals.first,earliest,pure,Except.pure,bind,Except.bind,List.forIn,List.forIn.loop]
    | some stamp =>
      have seq := ordered stamp rfl
      have self : stamp.before stamp = false := by simp [Moment.before]
      by_cases arrived : cut.before stamp = true
      · simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
          ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
          Advance.live,Option.any,prior,Arrivals.add,arrived,seq,Arrivals.first,earliest,pure,Except.pure,
          bind,Except.bind,List.forIn,List.forIn.loop]
      · have visible : known.before stamp = false := by
          simp [Moment.before] at current arrived ⊢
          omega
        simp [Agreement.decide,Agreement.review,Agreement.withStart,Agreement.finish,current,covered,no oc,no oi,no ci,signatures,pending,
          ordinaryOutcome,Id.run,who,Agreement.arrangement,clause,form,advance,Agreement.arrivals,msgs,
          Advance.live,Option.any,prior,Arrivals.add,arrived,visible,self,seq,Arrivals.first,earliest,pure,Except.pure,
          bind,Except.bind,List.forIn,List.forIn.loop]
        split <;> rfl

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

namespace Stability
variable {K P : Type} [DecidableEq K] [DecidableEq P]
private def preserves (x y : Arrivals) :=
  x.confirmed = [] → x.possible = [] → y.confirmed = []

private theorem add (x y u v : Arrivals) (sent proved cut l r : Moment) (delivery : Delivery)
    (time : l.before cut = false) (start : preserves x y)
    (a : x.add sent delivery proved cut l = .ok u)
    (b : y.add sent delivery proved cut r = .ok v) : preserves u v := by
  by_cases late : cut.before sent = true
  · simp [Arrivals.add,late,pure,Except.pure] at a b
    subst u v
    exact start
  have vis : l.before sent = false := by simp [Moment.before] at time late ⊢; omega
  by_cases pending : l.before proved = true
  · simp [Arrivals.add,late,vis,pending,pure,Except.pure,bind,Except.bind] at a
    subst u
    simp [preserves]
  cases delivery <;>
    simp [Arrivals.add,late,vis,pending,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at a b
  all_goals
    repeat' first | split at a | split at b
    all_goals simp [bind,Except.bind] at a b <;> subst_vars <;> simp [preserves] at * <;>
      first | contradiction | exact start | simp_all

variable (a : Agreement K P) (f : Facts K P) (signed cut l r : Moment)

private def step (m : Message K P) (x : Arrivals) : Except Problem (ForInStep Arrivals) := do
  let ref := a.ref
  if m.ref != ref || m.kind != .declineRelease then return .yield x
  if (m.sender == ref.original && m.recipient == ref.creditor) && !m.sent.before signed then
    return .yield (← x.add m.sent m.delivery m.provedOn cut l)
  return .yield x

private theorem eqLoop :
    a.arrivals f .declineRelease signed cut l =
      (do let s ← List.forIn.loop (step a signed cut l) f.messages {}
          pure s) := by
  rfl


private theorem loop (ms : List (Message K P)) (x y u v : Arrivals)
    (time : l.before cut = false) (start : preserves x y)
    (left : List.forIn.loop (step a signed cut l) ms x = .ok u)
    (right : List.forIn.loop (step a signed cut r) ms y = .ok v) : preserves u v := by
  induction ms generalizing x y with
  | nil =>
    simp [List.forIn.loop,pure,Except.pure] at left right
    subst_vars
    exact start
  | cons m ms ih =>
    rw [List.forIn.loop] at left right
    by_cases miss : (m.ref != a.ref || m.kind != .declineRelease) = true
    · simp [step,miss,pure,Except.pure,bind,Except.bind] at left right
      exact ih x y start left right
    by_cases valid : ((m.sender == a.ref.original && m.recipient == a.ref.creditor) && !m.sent.before signed) = true
    · cases p : x.add m.sent m.delivery m.provedOn cut l with
      | error => simp [step,miss,valid,p,pure,Except.pure,bind,Except.bind] at left
      | ok s =>
        cases q : y.add m.sent m.delivery m.provedOn cut r with
        | error => simp [step,miss,valid,q,pure,Except.pure,bind,Except.bind] at right
        | ok t =>
          simp [step,miss,valid,p,q,pure,Except.pure,bind,Except.bind] at left right
          exact ih s t (add _ _ _ _ _ _ _ _ _ _ time start p q) left right
    simp [step,miss,valid,pure,Except.pure,bind,Except.bind] at left right
    exact ih x y start left right


private theorem empty (x : Arrivals) (h : x.first = .ok none) :
    x.confirmed = [] ∧ x.possible = [] := by
  simp only [Arrivals.first] at h
  split at h
  · contradiction
  rename_i e
  have eq := Except.ok.inj h
  have no (xs : List Moment) (m : Moment) :
      xs.foldl (fun best t => some (Option.elim best t (earlier t))) (some m) ≠ none := by
    induction xs generalizing m with
    | nil => simp
    | cons t _ ih => exact ih _
  have noneSent : x.confirmed = [] := by
    cases t : x.confirmed with
    | nil => rfl
    | cons m ms =>
      rw [t] at eq
      exact False.elim (no ms m eq)
  refine ⟨noneSent,?_⟩
  rw [eq] at e
  cases t : x.possible with
  | nil => rfl
  | cons => simp [t,Option.any] at e

private theorem absent (x y : Arrivals)
    (time : l.before cut = false)
    (left : a.arrivals f .declineRelease signed cut l = .ok x)
    (right : a.arrivals f .declineRelease signed cut r = .ok y)
    (hx : x.first = .ok none) (m : Moment) (hy : y.first = .ok (some m)) : False := by
  rw [eqLoop] at left right
  have ll : List.forIn.loop (step a signed cut l) f.messages {} = .ok x := by
    cases h : List.forIn.loop (step a signed cut l) f.messages {} <;>
      simp [h,pure,Except.pure,bind,Except.bind] at left <;> exact congrArg Except.ok left
  have rr : List.forIn.loop (step a signed cut r) f.messages {} = .ok y := by
    cases h : List.forIn.loop (step a signed cut r) f.messages {} <;>
      simp [h,pure,Except.pure,bind,Except.bind] at right <;> exact congrArg Except.ok right
  obtain ⟨u,v⟩ := empty x hx
  have no := loop a signed cut l r _ {} {} _ _ time (fun _ _ => rfl) ll rr u v
  simp only [Arrivals.first] at hy
  rw [no] at hy
  split at hy <;> simp [earliest] at hy


private theorem unpack {α β : Type} {x : Except Problem α} {k : α → Except Problem β} {v : β} :
    (x >>= k) = .ok v ↔ ∃ z, x = .ok z ∧ k z = .ok v := by
  cases x <;> simp [bind,Except.bind]

private def result (m : Mode) (d : Decision) :=
  if (a.signers == .creditorAndIncoming && m == .replacement) then
    ∃ x t, a.arrivals f .declineRelease signed cut l = .ok x ∧ x.first = .ok t ∧
      d.mode = (if t.isSome then .solidary else m)
  else d.mode = m

private theorem thrown {α β : Type} (e : Problem) (k : α → Except Problem β) :
    (throw e >>= k) = .error e := rfl

private theorem via (k : Moment → Except Problem Decision) (d : Decision)
    (ok : a.withStart f signed cut l false k = .ok d) (yes : d.finding = .transferred) :
    ∃ t, k t = .ok d := by
  simp only [Agreement.withStart,pure_bind,thrown] at ok
  split at ok
  case inr => exact ⟨_,ok⟩
  obtain ⟨x,_,rest⟩ := unpack.mp ok
  obtain ⟨⟨p,q⟩,_,h⟩ := unpack.mp rest
  split at h
  · obtain ⟨y,_,u⟩ := unpack.mp h
    split at u <;> obtain ⟨t,_,e⟩ := unpack.mp u <;> cases t
    all_goals first | exact ⟨_,e⟩ | (simp only at e; split at e <;> first | contradiction | (cases e; cases p <;> contradiction))
  obtain ⟨t,_,e⟩ := unpack.mp h
  cases t
  · simp only at e
    split at e
    · contradiction
    cases e
    cases p <;> contradiction
  exact ⟨_,e⟩

set_option maxHeartbeats 1500000 in
private theorem shape (d : Decision) (ok : a.decide f cut l = .ok d)
    (yes : d.finding = .transferred) :
    l.before cut = false ∧ ∃ s m, a.signed f cut = some s ∧
      a.arrangement = .ok (.transferred,m) ∧ result a f s cut l m d := by
  simp only [Agreement.decide,Agreement.review,pure_bind,thrown] at ok
  split at ok
  · contradiction
  rename_i h
  refine ⟨Bool.eq_false_iff.mpr h,?_⟩
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  case h_2 => cases ok; contradiction
  rename_i s sign
  obtain ⟨⟨finding,m⟩,arr,ok⟩ := unpack.mp ok
  split at ok
  · cases ok
    simp_all
  rename_i transferred
  have eqf : finding = .transferred := by simpa using transferred
  subst finding
  refine ⟨s,m,sign,arr,?_⟩
  have use : a.withStart f s cut l false (a.finish f s cut l m) = .ok d := by
    split at ok
    · obtain ⟨z,_,sz⟩ := unpack.mp ok
      cases z
      · exact sz
      cases sz; contradiction
    exact ok
  obtain ⟨t,finish⟩ := via a f s cut l _ d use yes
  simp only [Agreement.finish,pure_bind] at finish
  split at finish
  · cases finish; contradiction
  unfold result
  split at finish
  · rename_i test
    rw [if_pos test]
    obtain ⟨x,hx,right⟩ := unpack.mp finish
    obtain ⟨u,hu,last⟩ := unpack.mp right
    refine ⟨x,u,hx,hu,?_⟩
    split at last
    · rename_i b
      rw [if_pos b]
      cases last
      rfl
    rename_i b
    rw [if_neg b]
    cases last
    rfl
  rename_i test
  rw [if_neg test]
  cases finish
  rfl
/-- При фиксированном срезе два положительных решения по одному досье
    совпадают по режиму перевода, даже при разных датах проверки. -/
theorem mode_unique (d e : Decision) (left : a.decide f cut l = .ok d)
    (right : a.decide f cut r = .ok e) (dl : d.finding = .transferred)
    (er : e.finding = .transferred) : d.mode = e.mode := by
  obtain ⟨hl,s,m,hs,hm,hd⟩ := shape a f cut l d left dl
  obtain ⟨hr,t,n,ht,hn,he⟩ := shape a f cut r e right er
  have st := Option.some.inj (hs.symm.trans ht)
  have mn := congrArg Prod.snd (Except.ok.inj (hm.symm.trans hn))
  change m = n at mn
  subst t n
  unfold result at hd he
  split at hd
  · rename_i test
    rw [if_pos test] at he
    obtain ⟨x,u,hx,hu,modeD⟩ := hd
    obtain ⟨y,v,hy,hv,modeE⟩ := he
    rw [modeD,modeE]
    cases u <;> cases v
    · rfl
    · exact False.elim (absent a f s cut l r x y hl hx hy hu _ hv)
    · exact False.elim (absent a f s cut r l y x hr hy hx hv _ hu)
    rfl
  rename_i test
  rw [if_neg test] at he
  exact hd.trans he.symm

end Stability

end Obligations.DebtAssumption
