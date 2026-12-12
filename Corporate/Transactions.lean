import Corporate.Voting

/-! Статьи 45 и 46 Закона об ООО. Общий режим. День и состав участников
фиксируются на момент сделки. Денежные величины приводятся к одной единице.
См. LAWS.md о фактах, которые необходимо установить до запуска. -/
namespace Corporate.Transactions
open Voting

/-- П. 2 ст. 46. При обязательном предложении вводится полная цена всех
потенциально приобретаемых бумаг. Для п. 13 Пленума предусмотрена отдельная ветка. -/
inductive Property where
  | buy (price : Nat)
  | dispose (price book : Nat)
  | grantUse (book : Nat)
  | license (book : Nat)
  | triggeringAcquisition (fullPrice : Nat)
  deriving Repr

private def Property.measures : Property → Nat × Nat
  | .buy p | .triggeringAcquisition p => (p,p)
  | .dispose p b => (p,b)
  | .grantUse b | .license b => (b,b)

def Property.boardEligible : Property → Bool
  | .grantUse _ | .license _ => false
  | _ => true

inductive Exposure where
  /-- Установленная группа взаимосвязанных сделок с непересекающимися объектами.
  Баланс берётся перед первой сделкой группы. -/
  | property (first : Property) (related : List Property := [])
  /-- Для плательщика по п. 13 Пленума — сумма за срок, для бессрочного договора
  за год, при переменных платежах — наибольшая сумма за год. -/
  | periodicPayer (relevantPayments : Nat)
  deriving Repr

def Exposure.value : Exposure → Nat
  | .property first rest =>
    let totals := rest.foldl (fun (p,b) x =>
      (p + x.measures.1, b + x.measures.2)) first.measures
    max totals.1 totals.2
  | .periodicPayer amount => amount

/-- Добавочные требования за нарушение по п. 11 Пленума № 27. -/
def valuationWithDefaultClaims (principal contingentClaims : Nat) (intendedDefault : Bool) : Nat :=
  principal + (if intendedDefault then contingentClaims else 0)

def Exposure.reachesQuarter (e : Exposure) (assets : Nat) : Bool :=
  match e with
  | .periodicPayer _ => 4 * e.value > assets
  | .property _ _ => 4 * e.value ≥ assets

/-- Установленное на дату сделки влияние на вид, продолжение или масштаб деятельности. -/
inductive BusinessEffect where
  | ordinary | cessation | changeOfActivity | significantScaleChange | unresolved
  deriving DecidableEq, Repr

/-- Общие для обеих статей исключения. Флаг означает установление всех признаков
соответствующего основания, например обязательности сделки И регулируемой цены. -/
structure SharedExceptions where
  soleMemberIsOnlyExecutive : Bool := false
  statutoryTransferOfOwnShare : Bool := false
  reorganizationTransfer : Bool := false
  compulsoryAtRegulatedPrice : Bool := false
  publicContractOnUsualTerms : Bool := false
  deriving Inhabited

def SharedExceptions.applies (x : SharedExceptions) : Bool :=
  x.soleMemberIsOnlyExecutive || x.statutoryTransferOfOwnShare || x.reorganizationTransfer ||
  x.compulsoryAtRegulatedPrice || x.publicContractOnUsualTerms

inductive MajorStatus where
  | excluded | belowThreshold | ordinary | major | needsFacts
  deriving DecidableEq, Repr

structure MajorFacts where
  assets : Option Nat
  exposure : Exposure
  businessEffect : BusinessEffect
  purchaseOnMandatoryOfferTerms : Bool := false
  matchingApprovedPrecontract46 : Bool := false

def majorStatus (f : MajorFacts) (x : SharedExceptions := {}) : MajorStatus := Id.run do
  if x.applies || f.purchaseOnMandatoryOfferTerms || f.matchingApprovedPrecontract46 then return .excluded
  if f.businessEffect == .ordinary then return .ordinary
  let some assets := f.assets | return .needsFacts
  if assets == 0 then return .needsFacts
  if !f.exposure.reachesQuarter assets then return .belowThreshold
  if f.businessEffect == .unresolved then return .needsFacts
  return .major

abbrev Person := String

/-- Прямые и косвенные права на распоряжение голосами/назначение уже установлены
по документам. РФ, субъект и муниципалитет исключаются именно как контролёры. -/
structure Control where
  holder : Person
  organization : Person
  publicHolder : Bool := false
  votes : Nat := 0
  totalVotes : Nat := 0
  appointsExecutive : Bool := false
  seatsAppointed : Nat := 0
  totalSeats : Nat := 0

def Control.established (c : Control) : Bool :=
  !c.publicHolder && (c.appointsExecutive ||
    (c.votes ≤ c.totalVotes && majority c.votes c.totalVotes) ||
    (c.seatsAppointed ≤ c.totalSeats && majority c.seatsAppointed c.totalSeats))

/-- Направленная пара (лицо, организация) для должностей, (родственник, родственник)
для родства. В relatives вносятся только супруги, родители, дети, братья/сёстры,
усыновители и усыновлённые. В actors — стороны, выгодоприобретатели, посредники
и представители. В managers — также должности в органах управляющей организации
контрагента, с самим контрагентом как вторым элементом. -/
structure Network where
  issuer : Person
  officers : List Person := [] -- члены СД, ЕИО, члены коллегиального исполнительного органа
  bindingInstructions : List Person := []
  relatives : List (Person × Person) := []
  controls : List Control := []
  managers : List (Person × Person) := []
  actors : List Person := []

def Network.controlledBy (n : Network) (p : Person) : List Person :=
  (n.controls.filter (fun c => c.holder == p && c.established)).map Control.organization

def Network.interested (n : Network) (p : Person) : Bool := Id.run do
  let qualify := n.officers.contains p || n.bindingInstructions.contains p ||
    (n.controlledBy p).contains n.issuer
  if !qualify then return false
  let kin := n.relatives.foldl (fun acc (a,b) =>
    if a == p then b :: acc else if b == p then a :: acc else acc) [p]
  let persons := kin ++ kin.bind n.controlledBy
  return persons.any fun person => n.actors.any fun actor =>
    person == actor || (n.controlledBy person).contains actor || n.managers.contains (person, actor)

def Network.interestedPersons (n : Network) : List Person :=
  let holders := n.controls.map Control.holder
  (n.officers ++ n.bindingInstructions ++ holders).eraseDups.filter n.interested

def Network.mayVoteOnInterest (n : Network) (p : Person) : Bool :=
  !n.interested p && !n.interestedPersons.any (fun holder => (n.controlledBy holder).contains p)

inductive Charter45 where
  | statutory | disapplied | differentProcedure
  deriving DecidableEq, Repr, Inhabited

structure InterestExceptions where
  ordinaryRepeatedComparableUninterested : Bool := false
  charterAllowsDemandWhenAllInterested : Bool := false
  placementOrRepurchaseOfOwnBonds : Bool := false
  matchingApprovedPrecontract45 : Bool := false
  approvedOpenAuctionTerms : Bool := false
  deriving Inhabited

inductive InterestStatus where
  | noInterest | excluded | disclosureOnly | statutory | charterProcedure | needsFacts
  deriving DecidableEq, Repr

/-- Малое исключение. Вторая граница — денежный предел Банка России
для активов общества на отчётную дату. Оба сравнения должны выполниться. -/
def smallDeal (propertyValue dealAmount assets cbrCap : Nat) : Option Bool :=
  if assets == 0 then none else some (1000 * propertyValue ≤ assets && dealAmount ≤ cbrCap)

def interestStatus (n : Network) (members : List Person) (charter : Charter45) (x : SharedExceptions)
    (exceptions : InterestExceptions) (small : Option Bool) : InterestStatus := Id.run do
  if n.interestedPersons.isEmpty then return .noInterest
  if charter == .disapplied then return .excluded
  if charter == .differentProcedure then return .charterProcedure
  if x.applies || exceptions.ordinaryRepeatedComparableUninterested ||
      exceptions.placementOrRepurchaseOfOwnBonds || exceptions.matchingApprovedPrecontract45 ||
      exceptions.approvedOpenAuctionTerms then return .excluded
  if members.isEmpty then return .needsFacts
  if members.all n.interested && n.interestedPersons.all members.contains &&
      !exceptions.charterAllowsDemandWhenAllInterested then return .excluded
  let some isSmall := small | return .needsFacts
  return if isSmall then .disclosureOnly else .statutory

inductive Applicant where
  | executive | managementBoardMember | director | company
  | members (capitalHeld totalCapital votesHeld totalVotes : Nat)
  deriving Repr

def onePercent (held total : Nat) : Bool := total > 0 && held ≤ total && 100 * held ≥ total

def mayRequestConsent : Applicant → Bool
  | .company => false
  | .members held total _ _ => onePercent held total
  | _ => true

def mayRequestInformation : Applicant → Bool
  | .director => true
  | .members _ _ held total => onePercent held total
  | _ => false

def maySue : Applicant → Bool
  | .company => true
  | who => mayRequestInformation who

inductive Body where
  | none | meeting | board | applyCharter | review
  deriving Repr, DecidableEq

structure Delegation where
  boardExists : Bool := false
  boardForMajor : Bool := false
  boardForInterest : Bool := false

def majorBody (f : MajorFacts) (state : MajorStatus) (d : Delegation) : Body :=
  match state, f.assets with
  | .needsFacts, _ | .major, none => .review
  | .major, some a =>
    match f.exposure with
    | .property first rest =>
      if d.boardExists && d.boardForMajor && first.boardEligible && rest.all Property.boardEligible &&
        2 * f.exposure.value ≤ a then .board else .meeting
    | .periodicPayer _ => .review -- вид договора для компетенции устанавливается отдельно
  | _, _ => .none

/-- Для п. 8 ст. 45 вводится применимая цена сделки или стоимость предмета.
Она может отличаться от базы п. 2 ст. 46. -/
def interestBody (state : InterestStatus) (major : MajorStatus) (requested : Bool)
    (d : Delegation) (value assets : Option Nat) : Body := Id.run do
  match state with
  | .noInterest | .excluded | .disclosureOnly => return .none
  | .needsFacts => return .review
  | .charterProcedure => return .applyCharter
  | .statutory =>
    if !requested then return .none
    if major == .major || !d.boardExists || !d.boardForInterest then return .meeting
    if major == .needsFacts then return .review
    let some a := assets | return .review
    let some v := value | return .review
    if a == 0 then return .review
    return if 10 * v ≤ a then .board else .meeting

structure Route where
  major : Body
  interest : Body
  deriving Repr, DecidableEq

def route (f : MajorFacts) (n : Network) (members : List Person) (x : SharedExceptions) (charter : Charter45)
    (exc : InterestExceptions) (small : Option Bool) (requester : Option Applicant)
    (d : Delegation) (interestValue : Option Nat) : Route :=
  let m := majorStatus f x
  let i := interestStatus n members charter x exc small
  let requested := requester.any fun who => match who with
    | .director => d.boardExists
    | _ => mayRequestConsent who
  ⟨majorBody f m d, interestBody i m requested d interestValue f.assets⟩

/-- На вход подаются все участники, в том числе отсутствующие. Порог устава может
повысить требуемую долю голосов. Применимо к вопросу, переданному именно ОСУ. -/
def meetingResult (r : Route) (n : Network) (votes : List Ballot)
    (majorExtra interestExtra : Option Quota := none) : Option Bool := Id.run do
  if r.major == .review || r.interest == .review || r.interest == .applyCharter then return none
  if !validRoster votes || (r.major != .meeting && r.interest != .meeting) then return none
  let allPass := assess (.ordinary majorExtra) votes == .thresholdMet
  if r.interest != .meeting then return some allPass
  let eligible := votes.filter fun v => n.mayVoteOnInterest v.memberId
  if eligible.isEmpty then return none -- специальный случай без голосующих, нужен отдельный разбор
  let independentPass := assess (.ordinary interestExtra) eligible == .thresholdMet
  return some ((r.major != .meeting || allPass) && independentPass)

def noticeDue : InterestStatus → Option Bool
  | .charterProcedure | .needsFacts => none
  | .statutory | .disclosureOnly => some true
  | .noInterest | .excluded => some false

/-- Обычный порядок СД по п. 4 ст. 45. По одному голосу на директора.
Для крупной сделки компетенция и правила голосования СД проверяются раздельно. -/
def boardInterestVote (n : Network) (directors : List (Person × Position))
    (extra : Option Quota := none) : Option Bool := Id.run do
  let votes := directors.map fun (id,pos) => Ballot.mk id 1 pos
  if !validRoster votes then return none
  let eligible := votes.filter fun v => !n.interested v.memberId
  if eligible.isEmpty then return none
  return some (assess (.ordinary extra) eligible == .thresholdMet)

/-- Извещение направляют всем незаинтересованным участникам и таким же членам
существующего СД. Критерий адресата в п. 3 отделён от критерия голосующего в п. 4. -/
def noticeRecipients (n : Network) (members directors : List Person) : List Person :=
  ((members ++ directors).filter (fun p => !n.interested p)).eraseDups

/-- Пункт 2. Получатели сообщения о подконтрольных организациях, должностях,
родственных связях и известных сделках. -/
def relationshipReportRecipients (hasBoard : Bool) : List Body :=
  if hasBoard then [.meeting, .board] else [.meeting]

/-- Пункт 3. Факт утверждения независимым ЕИО или всеми совместными ЕИО
установлен по способу представительства. -/
def annualInterestReportReady (executiveApproval boardInCharter boardApproval
    revisionBodyInCharter revisionApproval : Bool) : Bool :=
  executiveApproval && (!boardInCharter || boardApproval) && (!revisionBodyInCharter || revisionApproval)

structure ConsentTerms where
  priceSubjectAndEssentialTermsFixedOrDeterminable : Bool
  counterpartiesAndBeneficiariesIdentified : Bool
  tenderOrImpossibleToIdentifyInAdvance : Bool
  interestedPersonsAndGroundsIdentified : Bool

def consentContent (t : ConsentTerms) (interestApproval : Bool) : Bool :=
  t.priceSubjectAndEssentialTermsFixedOrDeterminable &&
  (t.counterpartiesAndBeneficiariesIdentified || t.tenderOrImpossibleToIdentifyInAdvance) &&
  (!interestApproval || t.interestedPersonsAndGroundsIdentified)

/-- При извещении сведения о сторонах и выгодоприобретателях требуются по п. 3
ст. 45. Послабление для решения о торгах из п. 3 ст. 46 сюда не переносится. -/
def noticeContent (t : ConsentTerms) : Bool :=
  t.priceSubjectAndEssentialTermsFixedOrDeterminable && t.counterpartiesAndBeneficiariesIdentified &&
    t.interestedPersonsAndGroundsIdentified

/-- П. 9 ст. 45. Изменение уже действующего устава для введения либо
исключения особого порядка. Все участники должны проголосовать за. -/
def charter45Amendment (votes : List Ballot) : Bool :=
  validRoster votes && votes.all (fun v => v.position == .yes)

/-- Даты исчислены по гражданскому календарю. По умолчанию передаётся дата
истечения одного года, явное условие решения имеет приоритет. -/
def consentExpiry (specified inferred : Option Nat) (oneYearEnd : Nat) : Nat :=
  (specified.orElse (fun _ => inferred)).getD oneYearEnd

def timelyNotice (sent dealDay : Nat) (days : Nat := 15) : Bool := sent + days ≤ dealDay

def informationDue (state : InterestStatus) (noConsent : Bool) (who : Applicant) : Option Bool :=
  match state with
  | .charterProcedure | .needsFacts => none
  | _ => some (state == .statutory && noConsent && mayRequestInformation who)

/-- Со дня получения требования прошло указанное число календарных дней. -/
def informationInTime (elapsedDays : Nat) : Bool := elapsedDays ≤ 20

/-- Установлена надлежащая осведомлённость контрагента в смысле соответствующей статьи.
Итог — проверка названных предпосылок иска в общем режиме. -/
def majorChallenge (m : MajorStatus) (who : Applicant)
    (consentViolation timely laterApprovalShown counterpartyKnowledge : Bool) : Option Bool :=
  if m == .needsFacts then none else some (m == .major && maySue who &&
    consentViolation && timely && !laterApprovalShown && counterpartyKnowledge)

def harmPresumed (noPriorOrLaterApproval informationWrongfullyWithheld rebutted : Bool) : Bool :=
  noPriorOrLaterApproval && informationWrongfullyWithheld && !rebutted

def interestChallenge (state : InterestStatus) (who : Applicant)
    (timely counterpartyKnowledge harmProvenOrPresumed : Bool) : Option Bool :=
  if state == .charterProcedure || state == .needsFacts then none else some
    (state == .statutory && maySue who && timely && counterpartyKnowledge && harmProvenOrPresumed)

theorem ordinary_never_major (f : MajorFacts) (x : SharedExceptions)
    (h : f.businessEffect = .ordinary) : majorStatus f x ≠ .major := by
  simp [majorStatus, h]; split <;> decide

theorem no_demand_no_interest_vote (m : MajorStatus) (d : Delegation) (v a : Option Nat) :
    interestBody .statutory m false d v a = .none := by rfl

theorem overlap_demand_goes_to_meeting (d : Delegation) (v a : Option Nat) :
    interestBody .statutory .major true d v a = .meeting := by rfl

theorem later_approval_defeats_major_claim (who : Applicant) (a b c : Bool) :
    majorChallenge .major who a b true c = some false := by simp [majorChallenge]

end Corporate.Transactions
