import Obligations.FutureClaim

/-! Сарбаш, гл. 4, § 9, с. 230–231. Форма исходной сделки и форма цессии.
Действие между сторонами, публичность для приобретателя имущества и защита
платежа должника проверяются по своим юридическим фактам. -/
namespace Obligations.ClaimTransfer.Formality
open Surety (Moment)
variable {Key Party Item : Type}

inductive Level where | oral | written | notarial deriving DecidableEq

def Level.join : Level → Level → Level
  | .notarial,_ | _,.notarial => .notarial
  | .written,_ | _,.written => .written
  | _,_ => .oral

def Level.satisfies (actual required : Level) := actual.join required == actual

inductive Medium where
  | oral
  | paper (assentsAuthenticated : Bool)
  | electronic (reproducible bothIdentified : Bool)
  | exchangedDocuments (contentsFixed partiesIdentified : Bool)
  | writtenOffer (signedByOfferor acceptedByProperPerformance : Bool)
  | notarized (signed verifiedByCompetentOfficer : Bool)
  deriving DecidableEq

def Medium.level : Medium → Level
  | .notarized true true => .notarial
  | .paper true | .electronic true true | .exchangedDocuments true true | .writtenOffer true true | .notarized true false => .written
  | _ => .oral

/-- Доказательство относится к цессии по указанному исходному договору.
Пустое ограничение по правам означает охват всех требований, описанных в нём. -/
structure Reference (Key Party : Type) where
  contract : Key
  deal : Key
  assignor : Party
  assignee : Party
  rights : Option (List Key) := none
  deriving DecidableEq

/-- Идентификация сделки по досье формы. Для перевода долга пара обозначает
стороны данного способа заключения договора. -/
def Reference.identifies [DecidableEq Key] [DecidableEq Party] (r : Reference Key Party)
    (source deal right : Key) (first second : Party) :=
  r.contract == source && r.deal == deal && r.assignor == first && r.assignee == second &&
    !r.rights.any (fun ids => !ids.contains right)

def Reference.covers [DecidableEq Key] [DecidableEq Party] (r : Reference Key Party) (source : Key)
    (p : Proposal Key Party) :=
  r.identifies source p.id p.move.right p.move.fromParty p.move.toParty

inductive WritingRule where | proofRestriction | expressInvalidity deriving DecidableEq
inductive Evidence where | uncertain | witnessesAlone | termsEstablishedIndependently deriving DecidableEq

structure Instrument (Key Party : Type) where
  ref : Reference Key Party
  executed : Moment
  availableAsEvidence : Moment
  medium : Medium

structure Validation (Key Party : Type) where
  ref : Reference Key Party
  /-- Исполнившая полностью или частично сторона и сторона, которая уклонилась
  от нотариального удостоверения. Это установленные судом обстоятельства. -/
  performedBy : Party
  evadedBy : Party
  claimant : Party
  /-- Вступившее в силу решение о признании данной сделки действительной. -/
  judgment : Moment

inductive Publicity (Key : Type) where
  | ordinary | exempt | differentRegistry (registry : Key) | specialRule
  deriving DecidableEq
inductive EntryKind where | application | orderToRegister | registered deriving DecidableEq

structure RegistryEntry (Key Party : Type) where
  ref : Reference Key Party
  registry : Key
  kind : EntryKind
  time : Moment

structure FileFacts (Key Party : Type) where
  source : Key
  /-- Форма фактически совершённой исходной сделки. none — иное основание права. -/
  originalForm : Option Level
  /-- Реестр, в котором закон требует регистрировать исходную сделку. -/
  originalRegistry : Option Key := none
  /-- Самостоятельный минимум для цессии и особо согласованная для её заключения форма. -/
  independentMinimum : Level := .oral
  agreedForConclusion : Level := .oral
  writingRule : WritingRule := .proofRestriction
  publicity : Publicity Key := .ordinary
  agreed : Moment
  completeThrough : Moment
  instruments : List (Instrument Key Party) := []
  /-- Когда фактически установлен способ совершения сделки, включая отсутствие
  более строгой формы. Само отсутствие предъявленного документа этого не доказывает. -/
  formSettledOn : Option Moment := none
  /-- Иные доказательства согласованных условий этой цессии в споре её сторон. -/
  otherProof : Evidence := .uncertain
  provedOn : Option Moment := none
  validation : Option (Validation Key Party) := none
  entries : List (RegistryEntry Key Party) := []

inductive Status where
  | compliant | establishedByOtherProof | validatedByCourt | evidenceMissing | invalid | notConcluded
  deriving DecidableEq
inductive Problem where
  | chronology | incompleteHistory | source | notCession | formEvidence | judgment | specialLaw | core (why : Issue)
  deriving DecidableEq

structure Review where
  minimum : Level
  observed : Level
  status : Status
  witnessesRestricted : Bool
  deriving DecidableEq

def FileFacts.required (f : FileFacts Key Party) :=
  ((f.originalForm.getD .oral).join f.independentMinimum).join f.agreedForConclusion

/-- Исходный договор и принадлежность проверяемого права ему устанавливаются
по источнику требования. sourceId передаётся из этого источника. -/
def FileFacts.reviewTransaction [DecidableEq Key] [DecidableEq Party] (f : FileFacts Key Party)
    (sourceId : Key) (applies : Reference Key Party → Bool) (opponents : Party → Party → Bool)
    (asOf : Moment) : Except Problem Review := do
  if sourceId != f.source then throw .source
  if f.completeThrough.before asOf then throw .incompleteHistory
  if asOf.before f.agreed then throw .chronology
  let min := f.required
  let mut observed := Level.oral
  for i in f.instruments do
    if !applies i.ref || i.executed != f.agreed || asOf.before i.availableAsEvidence then continue
    if i.availableAsEvidence.before i.executed then throw .chronology
    observed := observed.join i.medium.level
  if observed.satisfies min then return ⟨min,observed,.compliant,false⟩
  let settled := f.formSettledOn.any (fun time => !time.before f.agreed && !asOf.before time)
  if min = .notarial then
    if let some j := f.validation then
      if applies j.ref && !asOf.before j.judgment then
        if j.judgment.before f.agreed || j.claimant != j.performedBy ||
            !opponents j.performedBy j.evadedBy then throw .judgment
        return ⟨min,observed,.validatedByCourt,false⟩
    return ⟨min,observed,if settled then .invalid else .evidenceMissing,false⟩
  if !settled then return ⟨min,observed,.evidenceMissing,false⟩
  if !observed.satisfies f.agreedForConclusion then return ⟨min,observed,.notConcluded,true⟩
  if f.writingRule = .expressInvalidity then return ⟨min,observed,.invalid,true⟩
  let enough := f.otherProof == .termsEstablishedIndependently && f.provedOn.any (fun day => !day.before f.agreed && !asOf.before day)
  return ⟨min,observed,if enough then .establishedByOtherProof else .evidenceMissing,true⟩

def FileFacts.review [DecidableEq Key] [DecidableEq Party] (f : FileFacts Key Party) (sourceId : Key)
    (p : Proposal Key Party) (asOf : Moment) : Except Problem Review := do
  if sourceId != f.source then throw .source
  unless p.route matches .agreement .. do throw .notCession
  let opposed := fun a b => (a == p.move.fromParty && b == p.move.toParty) || (a == p.move.toParty && b == p.move.fromParty)
  f.reviewTransaction sourceId (fun evidence => evidence.covers f.source p) opposed asOf

def Status.barrier : Status → Except Problem (Option FormBarrier)
  | .compliant | .establishedByOtherProof | .validatedByCourt => .ok none
  | .invalid => .ok (some .invalid)
  | .notConcluded => .ok (some .notConcluded)
  | .evidenceMissing => .error .formEvidence

private def FileFacts.checkCut (facts : FileFacts Key Party) (f : File Key Party Item) (cut asOf : Moment) :
    Except Problem Unit := do
  if asOf.before cut || cut.before f.opening || !f.includesMove f.proposal.move.effective then throw .chronology
  if facts.completeThrough.before asOf || f.completeThrough.before cut then throw .incompleteHistory

def FileFacts.fileThrough [DecidableEq Key] [DecidableEq Party] (facts : FileFacts Key Party) (sourceId : Key)
    (f : File Key Party Item) (cut asOf : Moment) : Except Problem (File Key Party Item) := do
  facts.checkCut f cut asOf
  if facts.source != sourceId then throw .source
  unless f.proposal.route matches .agreement .. do throw .notCession
  if cut.before f.proposal.move.effective || !f.proposal.route.established then return {f with completeThrough := cut}
  if f.proposal.move.effective.before facts.agreed then throw .chronology
  if facts.publicity = .specialRule then throw .specialLaw
  let barrier ← (← facts.review sourceId f.proposal asOf).status.barrier
  return {f with completeThrough := cut,proposal := {f.proposal with formBarrier := barrier}}

/-- В общем режиме изменение сведений о регистрации само по себе не
меняет выписку сторон цессии. Для приобретателя проверка ниже иная. -/
theorem registryAndParties [DecidableEq Key] [DecidableEq Party] (facts : FileFacts Key Party)
    (sourceId : Key) (f : File Key Party Item) (cut asOf : Moment) (entries : List (RegistryEntry Key Party)) :
    ({facts with entries} : FileFacts Key Party).fileThrough sourceId f cut asOf = facts.fileThrough sourceId f cut asOf := rfl

/-- Даже если между кредиторами не установлена сила сделки, возможен
определённый ответ об исполнении должника по письменному уведомлению цедента. -/
def FileFacts.principalTotals [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (facts : FileFacts Key Party)
    (sourceId : Key) (f : File Key Party Item) (cut asOf : Moment) : Except Problem (Nat × Nat) := do
  match facts.fileThrough sourceId f cut asOf with
  | .ok file => (file.principalTotals cut).mapError Problem.core
  | .error .formEvidence =>
    let trial := fun (barrier : Option FormBarrier) =>
      ({f with proposal := {f.proposal with formBarrier := barrier}} : File Key Party Item).principalTotals cut
    let yes ← (trial none).mapError Problem.core
    let no ← (trial (some .invalid)).mapError Problem.core
    if yes == no then return yes else throw .formEvidence
  | .error e => throw e

inductive Knowledge where | knewOrShouldKnow | neitherKnewNorShouldKnow | unresolved deriving DecidableEq
structure Reliance (Party Key : Type) where
  purchaser : Party
  contract : Key
  right : Key
  /-- Дата, когда возникло конкурирующее право третьего лица. -/
  acquired : Moment
  knowledgeThen : Knowledge
inductive Effect where
  | noTransfer | registrationNotRequired | registered | informedThirdParty | protectedThirdParty | knowledgeEvidence
  deriving DecidableEq

def FileFacts.registrationAt [DecidableEq Key] (facts : FileFacts Key Party)
    (applies : Reference Key Party → Bool) (cut : Moment) (knowledge : Knowledge) : Except Problem Effect := do
  let required ← match facts.publicity with
    | .ordinary => pure facts.originalRegistry
    | .exempt => pure none
    | .differentRegistry which => pure (some which)
    | .specialRule => throw .specialLaw
  let some registry := required | return .registrationNotRequired
  let entries := facts.entries.filter (fun e => applies e.ref && e.registry == registry &&
    e.kind == .registered && !cut.before e.time)
  if entries.any (fun e => e.time.before facts.agreed) then throw .chronology
  if !entries.isEmpty then return .registered
  return match knowledge with
    | .knewOrShouldKnow => .informedThirdParty
    | .neitherKnewNorShouldKnow => .protectedThirdParty
    | .unresolved => .knowledgeEvidence

/-- Можно ли противопоставить уступку именно этому приобретателю по
обстоятельствам на дату приобретения. Приоритет иных прав здесь не определяется. -/
def FileFacts.effectOn [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (facts : FileFacts Key Party)
    (f : File Key Party Item) (third : Reliance Party Key) (asOf : Moment) : Except Problem Effect := do
  let cut := third.acquired
  let p := f.proposal
  if third.right != f.claim.id || third.purchaser == p.move.fromParty || third.purchaser == p.move.toParty ||
      third.purchaser == f.claim.debtor then throw .source
  let doc ← facts.fileThrough third.contract f cut asOf
  if cut.before p.move.effective then return .noTransfer
  if !(← doc.onTransfer |>.mapError Problem.core).finding.passes then return .noTransfer
  facts.registrationAt (fun ref => ref.covers facts.source p) cut third.knowledgeThen

/-- Для будущего требования источник берётся из самой продажи.
Оценивается форма ранее заключённой цессии, а движения долга начинаются с возникновения права. -/
def FileFacts.futureThrough [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (facts : FileFacts Key Party)
    (d : Future.Deal Key Party Item) (r : Future.Right Key Party Item) (h : Future.History Key Party Item)
    (cut asOf : Moment) (limits : Future.Restrictions Key Party := {}) :
    Except (Sum Future.Problem Problem) (Future.Snapshot Key Party Item) := do
  if facts.agreed != d.agreed || facts.source != r.contract then throw (.inr .source)
  let s ← (d.atTime r h cut asOf limits).mapError Sum.inl
  let some file := s.file | return s
  let doc ← (facts.fileThrough r.contract file cut asOf).mapError Sum.inr
  return {s with file := some doc}

end Obligations.ClaimTransfer.Formality
