import Corporate.Voting

/-! Первый постатейный разбор 14-ФЗ. У каждой функции указан проверяемый фрагмент.
День в пределах срока, рабочий день и календарный месяц — разные входы:
применимый календарь и исходную дату устанавливает пользователь.
Денежные величины — в одной единице, явно указанные рублёвые пороги — в рублях. -/
namespace Corporate.CompanyLaw
open Voting

-- Общие положения и учреждение

-- Ст. 1 | п. 3 | Применимость специального режима иностранных инвестиций к сделке с долями стратегического ООО
def strategicInvestmentReferral (foreignInvestorOrGroup strategicCompany dealWithShares : Bool) : Bool :=
  foreignInvestorOrGroup && strategicCompany && dealWithShares

-- Ст. 2 | п. 1 | Предел солидарной ответственности участника с неполностью оплаченной долей
def unpaidExposure (nominal paid outstandingCompanyDebt : Nat) : Nat :=
  min outstandingCompanyDebt (nominal - paid)

-- Ст. 3 | пп. 1–2 | Чьё обязательство покрывает имущество общества по общему правилу
inductive Debtor where | company | member deriving DecidableEq, Repr
def companyPropertyLiable (debtor : Debtor) : Bool := debtor == .company

-- Ст. 4 | п. 1 | Обязательное обозначение организационной формы в русском фирменном наименовании
inductive NameForm where | fullWords | abbreviation | missing deriving DecidableEq, Repr
def nameDesignation (shortName : Bool) (form : NameForm) : Bool :=
  form == .fullWords || (shortName && form == .abbreviation)

-- Ст. 5 | п. 1 | Порог решения ОСУ о создании филиала или открытии представительства
def branchVotes (yes total : Nat) (extra : Option Quota := none) : Bool :=
  total > 0 && yes ≤ total && twoThirds yes total && meetsExtra extra yes total

-- Ст. 6 | п. 4 | Зависимость ООО при участии другого хозяйственного общества свыше одной пятой капитала
def dependentCompany (otherBusinessCompany : Bool) (held capital : Nat) : Bool :=
  otherBusinessCompany && held ≤ capital && 5 * held > capital

inductive MemberLimit where | withinLimit | cureWithinYear | judicialLiquidationOnClaim deriving DecidableEq, Repr

-- Ст. 7 | п. 3 | Последствия превышения 50 участников для продолжающего существовать ООО
def memberLimit (currentMembers : Nat) (yearAfterExcessExpired : Bool) : MemberLimit :=
  if currentMembers ≤ 50 then .withinLimit
  else if yearAfterExcessExpired then .judicialLiquidationOnClaim else .cureWithinYear

inductive PersonalTerm where | additionalRight | additionalDuty deriving Repr
inductive Transfer where | allocateToAcquirer | staysPersonal deriving DecidableEq, Repr

-- Ст. 8 | п. 2 | Судьба индивидуального дополнительного права при отчуждении доли
-- Ст. 9 | п. 2 | Судьба индивидуальной дополнительной обязанности при отчуждении доли
def transferPersonalTerm : PersonalTerm → Transfer
  | .additionalRight | .additionalDuty => .staysPersonal

-- Ст. 10 | единственный абзац | Материальные основания иска об исключении участника
def exclusionGrounds (grossBreach makesBusinessImpossible substantiallyHinders : Bool) : Bool :=
  grossBreach || makesBusinessImpossible || substantiallyHinders

-- Ст. 11 | п. 6 | Ответственность общества по одобренным предрегистрационным обязательствам учредителей
def foundersDebtLimit (laterApproved : Bool) (debt paidCapital : Nat) : Nat :=
  if laterApproved then min debt (paidCapital / 5) else 0

-- Ст. 12 | п. 3 | Максимальная плата с участника за копию действующего устава
def charterCopyChargeAllowed (fee reproductionCost : Nat) : Bool := fee ≤ reproductionCost

-- Ст. 13 | единственный абзац, совместно с п. 3 ст. 2 | Момент создания ООО при государственной регистрации
def existsOn (registration : Option Nat) (day : Nat) : Bool := registration.any (· ≤ day)

-- Уставный капитал, доли, прибыль

-- Ст. 14 | п. 1 | Минимум капитала обычного ООО в рублях и сумма номиналов долей
def ordinaryCapital (declaredRubles : Nat) (nominals : List Nat) : Bool :=
  declaredRubles ≥ 10000 && nominals.foldl (· + ·) 0 == declaredRubles

-- Ст. 15 | п. 2 | Единогласная оценка неденежного вклада и предел по заключению оценщика
def noncashValuation (unanimous : Bool) (approvedNominal independentAppraisal : Nat) : Bool :=
  unanimous && approvedNominal ≤ independentAppraisal

-- Ст. 16 | пп. 1, 3 | Часть доли, переходящая обществу по истечении срока оплаты
def unpaidShareToCompany (paymentPeriodExpired : Bool) (nominal paid : Nat) : Nat :=
  if paymentPeriodExpired then nominal - paid else 0

-- Ст. 17 | пп. 1–2 | Полная оплата капитала перед увеличением и оговорка о вкладах третьих лиц
def increaseFundingAllowed (fullyPaid usesThirdParty charterForbids : Bool) : Bool :=
  fullyPaid && !(usesThirdParty && charterForbids)

-- Ст. 18 | пп. 1–2 | Предел увеличения капитала за счёт имущества и порог голосов
def increaseFromAssets (increase netAssets capital reserve yes total : Nat) (extra : Option Quota := none) : Bool :=
  increase > 0 && capital + reserve + increase ≤ netAssets && branchVotes yes total extra

-- Ст. 19.1 | п. 1 | Запрет отдельным категориям ООО быть заёмщиками по конвертируемому займу
def convertibleBorrowerBarred (creditInstitution noncreditFinancial strategicCompany : Bool) : Bool :=
  creditInstitution || noncreditFinancial || strategicCompany

-- Ст. 20 | п. 1 | Какую дату применять для минимального капитала при его уменьшении
def reductionFloor (mandatory : Bool) (minimumAtRegistration minimumAtFiling : Nat) : Nat :=
  if mandatory then minimumAtRegistration else minimumAtFiling

-- Ст. 21 | п. 3 | Предел отчуждения доли до полной оплаты
def paidShareTransfer (nominal paid transferring : Nat) : Bool :=
  transferring > 0 && transferring ≤ paid && paid ≤ nominal

-- Ст. 22 | п. 1 | Голосование о залоге третьему лицу с исключением залогодателя
def pledgeToOutsider (charterForbids : Bool) (pledger : String) (votes : List Ballot)
    (extra : Option Quota := none) : Option Bool := Id.run do
  if !validRoster votes || !(votes.map Ballot.memberId).contains pledger then return none
  let others := votes.filter (fun v => v.memberId != pledger)
  if charterForbids then return some false
  if others.isEmpty then return none
  return some (assess (.ordinary extra) others == .thresholdMet)

inductive MemberVote where | yes | no | abstained | didNotVote deriving DecidableEq, Repr
inductive BuyoutResolution where | majorTransaction | generalContributions19 | other deriving DecidableEq, Repr

-- Ст. 23 | п. 2 | Выкуп доли несогласного участника после решения ОСУ о крупной сделке или увеличении по п. 1 ст. 19
def buyoutOnResolution (resolution : BuyoutResolution) (vote : MemberVote)
    (notarized : Bool) (daysSinceStatutoryTrigger : Nat) : Bool :=
  resolution != .other && (vote == .no || vote == .didNotVote) && notarized && daysSinceStatutoryTrigger ≤ 45

-- Ст. 24 | п. 1 | Исключение собственных долей ООО из голосования и распределения
def externalShares (capital treasury : Nat) : Option Nat :=
  if treasury ≤ capital then some (capital - treasury) else none

inductive Foreclosure where | judicial | nonjudicialPledge deriving Repr

-- Ст. 25 | п. 1 | Судебное и внесудебное основания обращения взыскания на долю
def foreclosureBasis (path : Foreclosure) (judgment insufficientOtherAssets extrajudicialPledgeClause : Bool) : Bool :=
  match path with
  | .judicial => judgment && insufficientOtherAssets
  | .nonjudicialPledge => extrajudicialPledgeClause

-- Ст. 26 | пп. 1, 2 | Право на выход и запрет оставить общество без участников
def exitByCharter (personalExitRight : Bool) (members withdrawing : Nat) : Bool :=
  personalExitRight && 0 < withdrawing && withdrawing < members

-- Ст. 27 | пп. 1, 4 | Решение о вкладах в имущество при наличии обязанности в уставе
def propertyContributionVote (obligationInCharter : Bool) (yes total : Nat) (extra : Option Quota := none) : Bool :=
  obligationInCharter && branchVotes yes total extra

-- Ст. 28 | п. 3 | Срок выплаты распределённой прибыли, включая отсутствие срока в решении и уставе
def profitPaymentTerm (specifiedDays : Option Nat) : Option Nat :=
  let days := specifiedDays.getD 60
  if days ≤ 60 then some days else none

structure Solvency where
  insolventNow : Bool
  wouldBecomeInsolvent : Bool
  netAssetsNow : Int
  netAssetsAfter : Int
  capitalAndReserve : Nat
  otherStatutoryBar : Bool := false

def solventFor (s : Solvency) : Bool :=
  !s.insolventNow && !s.wouldBecomeInsolvent && !s.otherStatutoryBar &&
  s.capitalAndReserve ≤ s.netAssetsNow && s.capitalAndReserve ≤ s.netAssetsAfter

-- Ст. 29 | пп. 1, 2 | Разные ограничения для распределения прибыли и выплаты уже распределённой суммы
def mayDistributeProfit (s : Solvency) (capitalPaid buyoutPaid : Bool) : Bool :=
  capitalPaid && buyoutPaid && solventFor s
def mayPayDeclaredProfit := solventFor

-- Ст. 30 | п. 1 | Создание резервного фонда в пределах порядка и размера, установленных уставом
def charterFund (procedureObserved : Bool) (amount charterAmount : Nat) : Bool :=
  procedureObserved && amount == charterAmount

-- Ст. 31 | п. 2 | Оплата капитала как условие выпуска облигаций
def bondCapitalCondition (paid capital : Nat) : Bool := capital > 0 && paid == capital

-- Ст. 31.1 | п. 1 | Начало обязанности вести и хранить список участников
def mustKeepMemberRegister := existsOn

-- Органы управления, решения и документы

-- Ст. 32 | п. 1 | Вес голосов пропорционально доле при обычном порядке устава
def proportionalVote (memberNominal capital votes allVotes : Nat) : Bool :=
  capital > 0 && allVotes > 0 && memberNominal ≤ capital && votes ≤ allVotes &&
    votes * capital == memberNominal * allVotes

-- Ст. 34 | п. 2 | Окно очередного заседания для утверждения годовых результатов
def annualMeetingWindow (date twoMonthBoundary fourMonthBoundary : Nat) : Bool :=
  twoMonthBoundary ≤ date && date ≤ fourMonthBoundary

-- Ст. 35 | пп. 1–2 | Требование участников о внеочередном собрании и пятидневный срок решения
def extraordinaryDemand (held total : Nat) (lowerCharterThresholdMet : Bool := false) : Bool :=
  total > 0 && held > 0 && held ≤ total && (10 * held ≥ total || lowerCharterThresholdMet)
def extraordinaryResponseTimely (elapsedDays : Nat) : Bool := elapsedDays ≤ 5

-- Ст. 36 | пп. 1, 4 | Заблаговременность уведомления при обычном и сокращённом уставном сроке
def meetingNotice (daysBefore : Nat) (shorterCharterDays : Option Nat := none) : Bool :=
  daysBefore ≥ min 30 (shorterCharterDays.getD 30)

-- Ст. 37.1 | пп. 1–2 | Дистанционное участие, идентификация, обсуждение и возможность присутствовать очно
def remoteSession (identified canDiscuss canVote physicalVenue charterAllowsNoVenue : Bool) : Bool :=
  identified && canDiscuss && canVote && (physicalVenue || charterAllowsNoVenue)

inductive MeetingMode where | meeting | mixed | postalOnly deriving DecidableEq, Repr

-- Ст. 38 | п. 3 | Допустимый способ утверждения годового отчёта и годовой отчётности
def annualAccountsMode (mode : MeetingMode) : Bool := mode != .postalOnly

-- Ст. 38.1 | п. 3 | Окончание приёма заочных бюллетеней при совмещённом голосовании
def mixedClosingDay (meetingDay closingDay : Nat) : Bool := closingDay + 2 == meetingDay

-- Ст. 38.2 | пп. 1, 3 | Три рабочих дня на протокол и десять календарных дней на направление копии
def minutesTiming (workdaysToMinutes daysFromMinutesToDispatch : Nat) : Bool :=
  workdaysToMinutes ≤ 3 && daysFromMinutesToDispatch ≤ 10

-- Ст. 39 | единственный абзац | Письменная форма решения единственного участника и специальное нотариальное подтверждение
def soleMemberForm (written notarizationRequired notarized : Bool) : Bool :=
  written && (!notarizationRequired || notarized)

-- Ст. 40 | подп. 1 п. 3 | Представительство общества действующим ЕИО без доверенности
def representationBasis (isActingExecutive hasValidPowerOfAttorney : Bool) : Bool :=
  isActingExecutive || hasValidPowerOfAttorney

-- Ст. 41 | п. 1 | Личное требование к члену коллегиального исполнительного органа
inductive Candidate where | individualMember | individualNonmember | legalEntity deriving DecidableEq, Repr
def managementBoardPerson (p : Candidate) : Bool := p != .legalEntity

-- Ст. 42 | пп. 1–2 | Через кого общество действует после договорной передачи полномочий ЕИО
inductive ExecutiveActor where | executive | manager deriving DecidableEq, Repr
def executiveActor (effectiveManagementContract : Bool) : ExecutiveActor :=
  if effectiveManagementContract then .manager else .executive

-- Ст. 43 | п. 1 | Основания заявления участника по вопросу об оспаривании решения ОСУ
def participantChallenge (vote : MemberVote) (violatesRules infringesRights : Bool) : Bool :=
  (vote == .no || vote == .didNotVote) && violatesRules && infringesRights

-- Ст. 44 | пп. 2, 4 | Индивидуальное исключение при голосовании против и солидарность нескольких ответственных лиц
def boardVoteExclusion (vote : MemberVote) : Bool := vote == .no || vote == .didNotVote
def jointLiability (personsEstablishedLiable : Nat) : Bool := personsEstablishedLiable ≥ 2

-- Ст. 47 | п. 3 | Заключение ревизионной комиссии до утверждения годовой отчётности
def accountsRevisionGate (revisionBodyApplicable conclusionAvailable : Bool) : Bool :=
  !revisionBodyApplicable || conclusionAvailable

-- Ст. 48 | п. 3 | Первоначальная оплата аудита по требованию участника и возмещение по решению ОСУ
def auditCostToMember (memberPaid : Nat) (reimbursementResolved : Option Nat) : Option Nat :=
  let reimbursed := reimbursementResolved.getD 0
  if reimbursed ≤ memberPaid then some (memberPaid - reimbursed) else none

-- Ст. 49 | пп. 1–2 | Ежегодное раскрытие отчётности при публичном размещении эмиссионных бумаг
def annualDisclosure (publicPlacement otherFederalGround : Bool) : Bool := publicPlacement || otherFederalGround

-- Ст. 50 | п. 3 | Предельная плата за копии документов с учётом запрошенной пересылки
def documentFeeCap (copyCost postage : Nat) (shippingRequested : Bool) : Nat :=
  copyCost + (if shippingRequested then postage else 0)

-- Ст. 50.1 | единственный абзац | Объём раскрытия сведений о сделке при установленном Правительством основании
inductive Disclosure where | general | restricted | exempt deriving DecidableEq, Repr
def effectiveDisclosure (withinGovernmentCaseAndRecipient : Bool) (allowed : Disclosure) : Disclosure :=
  if withinGovernmentCaseAndRecipient then allowed else .general

-- Реорганизация, ликвидация и действие во времени

inductive Reorganization where | merger | accession | division | spinOff | conversion deriving DecidableEq, Repr

-- Ст. 51 | п. 3 | Юридический момент завершения реорганизации и особый случай присоединения
def reorganizationComplete (kind : Reorganization) (successorsRegistered lastAccessionEnded : Bool) : Bool :=
  if kind == .accession then lastAccessionEnded else successorsRegistered

structure Succession where
  predecessorContinues : Bool
  allRightsAndDutiesTransfer : Bool
  deriving Repr, DecidableEq

/-- Число участвующих в слиянии и число образуемых при разделении обществ
начинаются с двух. Для присоединения и выделения достаточно одного. -/
inductive StructureChange where
  | merger (additionalBeyondTwo : Nat)
  | accession (additionalBeyondOne : Nat)
  | division (additionalBeyondTwo : Nat)
  | spinOff (additionalBeyondOne : Nat)
  deriving Repr

structure Entities where
  terminated : Nat
  created : Nat
  continuing : Nat
  deriving Repr, DecidableEq

-- Ст. 52 | п. 1 | Судьба первоначальных обществ и объём правопреемства при слиянии
-- Ст. 53 | п. 1 | Судьба присоединяемого общества при присоединении
-- Ст. 54 | пп. 1, 4 | Судьба разделяемого общества и передача прав новым обществам
-- Ст. 55 | пп. 1, 3 | Выделение с сохранением первоначального общества и передачей части прав
def reorganizationEntities : StructureChange → Entities
  | .merger more => ⟨2 + more, 1, 0⟩
  | .accession more => ⟨1 + more, 0, 1⟩
  | .division more => ⟨1, 2 + more, 0⟩
  | .spinOff more => ⟨0, 1 + more, 1⟩

def succession : StructureChange → Succession
  | .spinOff _ => ⟨true, false⟩
  | _ => ⟨false, true⟩

-- Ст. 56 | п. 1 | Перечень форм, в которые вправе преобразоваться ООО
inductive Destination where | otherBusinessCompany | partnership | productionCoop | other deriving DecidableEq, Repr
def conversionForm (target : Destination) : Bool := target != .other

-- Ст. 57 | п. 3 | Переход полномочий по управлению к назначенной ликвидационной комиссии
inductive LiquidationActor where | ordinaryBodies | commission deriving DecidableEq, Repr
def liquidationActor (commissionAppointed : Bool) : LiquidationActor :=
  if commissionAppointed then .commission else .ordinaryBodies

-- Ст. 58 | пп. 1–2 | Две очереди после расчётов с кредиторами и нехватка имущества на невыплаченную прибыль
def liquidationPools (assetsAfterCreditors declaredUnpaidProfit : Nat) : Nat × Nat :=
  (min assetsAfterCreditors declaredUnpaidProfit, assetsAfterCreditors - declaredUnpaidProfit)

-- Ст. 59 | п. 1 | Начало действия закона для корректных календарных дат в формате ГГГГММДД
def actInForce (dateYYYYMMDD : Nat) : Bool := dateYYYYMMDD ≥ 19980301

theorem liquidation_conserves_assets (assets profit : Nat) :
    (liquidationPools assets profit).1 + (liquidationPools assets profit).2 = assets := by
  simp [liquidationPools, Nat.min_def]
  split <;> omega

theorem distribution_requires_payment_solvency (s : Solvency) (c b : Bool)
    (h : mayDistributeProfit s c b = true) : mayPayDeclaredProfit s = true := by
  cases c <;> cases b <;> simp_all [mayDistributeProfit, mayPayDeclaredProfit]

example : dependentCompany true 20 100 = false ∧ dependentCompany true 21 100 = true := by decide
example : unpaidShareToCompany true 100 75 = 25 ∧ paidShareTransfer 100 75 76 = false := by decide
example : increaseFromAssets 10 110 100 0 2 3 = true ∧ increaseFromAssets 11 110 100 0 2 3 = false := by decide
example : buyoutOnResolution .majorTransaction .abstained true 15 = false ∧
    buyoutOnResolution .majorTransaction .didNotVote true 45 = true := by decide
example : actInForce 19980228 = false ∧ actInForce 19980301 = true := by decide

-- Порог для филиала выдержан ровно двумя третями, повышенный порог меняет исход.
example : branchVotes 2 3 = true ∧ branchVotes 2 3 (some ⟨3,4,by decide,by decide⟩) = false ∧
    memberLimit 50 true = .withinLimit ∧ memberLimit 51 true = .judicialLiquidationOnClaim := by decide
example : strategicInvestmentReferral true true true = true ∧ unpaidExposure 100 80 30 = 20 ∧
    companyPropertyLiable .member = false ∧ nameDesignation false .abbreviation = false ∧
    nameDesignation true .abbreviation = true := by decide
example : transferPersonalTerm .additionalRight = .staysPersonal ∧
    transferPersonalTerm .additionalDuty = .staysPersonal ∧ exclusionGrounds false false true = true ∧
    foundersDebtLimit true 500 100 = 20 ∧ foundersDebtLimit false 500 100 = 0 ∧
    charterCopyChargeAllowed 51 50 = false := by decide
example : existsOn (some 6) 5 = false ∧ mustKeepMemberRegister (some 6) 6 = true ∧
    ordinaryCapital 10000 [6000,4000] = true ∧ ordinaryCapital 9999 [9999] = false ∧
    noncashValuation true 101 100 = false ∧ increaseFundingAllowed true true true = false ∧
    convertibleBorrowerBarred false false true = true ∧ reductionFloor true 10000 15000 = 10000 := by decide
example : pledgeToOutsider false "А" [⟨"А",90,.yes⟩,⟨"Б",10,.absent⟩] = some false ∧
    externalShares 100 30 = some 70 ∧ foreclosureBasis .judicial true false false = false ∧
    foreclosureBasis .nonjudicialPledge false false true = true ∧ exitByCharter true 2 2 = false ∧
    propertyContributionVote false 3 3 = false := by decide
example : profitPaymentTerm none = some 60 ∧ profitPaymentTerm (some 61) = none ∧
    charterFund true 5 5 = true ∧ bondCapitalCondition 99 100 = false ∧
    proportionalVote 2 3 20 30 = true ∧ annualMeetingWindow 99 100 160 = false ∧
    extraordinaryDemand 1 10 = true ∧ extraordinaryResponseTimely 6 = false := by decide
example : meetingNotice 20 (some 20) = true ∧ meetingNotice 20 = false ∧
    remoteSession true true true false false = false ∧ annualAccountsMode .postalOnly = false ∧
    mixedClosingDay 30 28 = true ∧ minutesTiming 3 10 = true ∧ minutesTiming 4 10 = false ∧
    soleMemberForm true true false = false := by decide
example : representationBasis true false = true ∧ managementBoardPerson .legalEntity = false ∧
    executiveActor true = .manager ∧ participantChallenge .abstained true true = false ∧
    boardVoteExclusion .no = true ∧ jointLiability 2 = true ∧ accountsRevisionGate true false = false ∧
    auditCostToMember 100 (some 40) = some 60 ∧ annualDisclosure true false = true ∧
    documentFeeCap 20 5 false = 20 ∧ effectiveDisclosure false .exempt = .general := by decide
example : reorganizationComplete .accession true false = false ∧
    reorganizationEntities (.merger 1) = ⟨3,1,0⟩ ∧ reorganizationEntities (.accession 1) = ⟨2,0,1⟩ ∧
    reorganizationEntities (.division 0) = ⟨1,2,0⟩ ∧ reorganizationEntities (.spinOff 0) = ⟨0,1,1⟩ ∧
    conversionForm .productionCoop = true ∧ liquidationActor true = .commission ∧
    liquidationPools 70 100 = (70,0) := by decide

end Corporate.CompanyLaw
