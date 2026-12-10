import Obligations.AssignmentBargain

namespace Obligations.ClaimTransfer.Bargain
open Surety (Moment)
variable {Key Party Item Act : Type} {face : Nat}

/-- Установлено, какая сумма из конкретного поступления ненадлежащему
получателю действительно получена в счёт уступленного права. Ноль — например,
ошибочный повторный перевод, подлежащий отдельному расчёту с плательщиком. -/
structure Attribution (Key Party : Type) where
  deal : Key
  right : Key
  receipt : Key
  collector : Party
  beneficiary : Party
  qualified : Nat
  knownOn : Moment

structure Turnover where
  least : Nat := 0
  most : Nat := 0
  handed : Nat := 0
  deriving DecidableEq

def Turnover.balance (t : Turnover) : Except Problem Nat :=
  if t.least = t.most then .ok t.least else .error .classification

private def Turnover.addLot [DecidableEq Key] [DecidableEq Party] (t : Turnover)
    (rule : CollectionRule) (id right receipt : Key) (old newHolder : Party) (lot : AtOld)
    (evidence : List (Attribution Key Party)) (asOf : Moment) : Except Problem Turnover := do
  let reported := (evidence.filter (fun e => e.deal == id && e.right == right && e.receipt == receipt &&
    e.collector == old && e.beneficiary == newHolder && !asOf.before e.knownOn)).map Attribution.qualified
  let (lo,hi) ← match reported.eraseDups with
    | [] => pure (0,lot.possibleAssigned)
    | [n] => if n > lot.possibleAssigned then throw .receiptEvidence else pure (n,n)
    | _ => throw .receiptEvidence
  return ⟨t.least+lot.owed rule lo,t.most+lot.owed rule hi,t.handed+lot.forwarded⟩

def turnover [DecidableEq Key] [DecidableEq Party] (s : Account Key Party face) (f : File Key Party Item)
    (evidence : List (Attribution Key Party)) (asOf : Moment) : Except Problem Turnover :=
  s.atOld.foldlM (fun t (id,lot) => t.addLot f.collectionRule f.proposal.id f.claim.id id f.claim.creditor
    f.proposal.move.toParty lot evidence asOf) {}

private def pairTurnover [DecidableEq Key] [DecidableEq Party] (s : ChainState Key Party face)
    (deal right : Key) (old current : Party) (rule : CollectionRule)
    (evidence : List (Attribution Key Party)) (asOf : Moment) : Except Problem Turnover :=
  s.account.atOld.foldlM (fun total (id,lot) =>
    if s.collectionParties.lookup id == some (old,current) then
      total.addLot rule deal right id old current lot evidence asOf else pure total) {}

structure GroundForm (Key Party : Type) where
  /-- Исходное право, по которому установлена форма общего договора уступки. -/
  right : Key
  facts : Formality.FileFacts Key Party

structure Book (Key Party Item : Type) where
  contract : Contract Key Party Item
  facts : Facts Key Party Item
  /-- Для расчёта доли поступлений перечень охватывает все права этого договора. -/
  rights : List (Future.Right Key Party Item)
  history : Future.History Key Party Item
  /-- Исходная выписка о приобретении права у другого лица, если цедент — промежуточный кредитор. -/
  upstream : Key → Option (File Key Party Item) := fun _ => none
  limits : Key → Future.Restrictions Key Party := fun _ => {}
  groundForm : Option (GroundForm Key Party) := none
  /-- Если предусмотрен отдельный двусторонний акт, его форма оценивается
  самостоятельно, на момент акта. Непредставленный параметр означает, что
  остальные условия действительности уже установлены в фактах казуса. -/
  actForm : Key → Option (Formality.FileFacts Key Party) := fun _ => none
  evidence : List (Attribution Key Party) := []

inductive Ground where
  | notAgreed | binding (fromTime : Moment) | defective (why : FormBarrier) (signed : Moment)
  deriving DecidableEq

structure Position (Key Party Item : Type) where
  right : Key
  debtor : Party
  item : Item
  stage : Future.Stage
  instrument : Option Instrument
  finding : Option Finding := none
  holder : Option Party := none
  /-- Остатки у первоначального кредитора и цессионария по основному долгу. -/
  original : Nat := 0
  assigned : Nat := 0
  elsewhere : Nat := 0
  discharged : Nat := 0
  byIdentity : Nat := 0
  actuallyReceived : Nat := 0
  collected : Except Problem Turnover := .ok {}

structure Statement (Key Party Item : Type) where
  ground : Ground
  consideration : Option (Consideration Item)
  positions : List (Position Key Party Item)

private def Book.formation [DecidableEq Key] [DecidableEq Party] (b : Book Key Party Item)
    (agreed asOf : Moment) : Except Problem Ground := do
  let c := b.contract
  let some g := b.groundForm | return .binding agreed
  let some source := b.rights.find? (fun r => r.claim.id == g.right) | throw (.form .source)
  let expected := (b.upstream g.right).map (fun f => f.proposal.move.toParty)
  if g.facts.agreed != agreed || expected.getD source.claim.creditor != c.assignor then throw (.form .source)
  let p : Proposal Key Party := {id := c.id,move := ⟨source.claim.id,source.claim.debtor,c.assignor,c.assignee,agreed⟩,
                                 route := .agreement true true}
  if g.facts.publicity matches .specialRule then throw (.form .specialLaw)
  let review ← (g.facts.review source.contract p asOf).mapError Problem.form
  match review.status with
  | .evidenceMissing => throw (.form .formEvidence)
  | .invalid => return .defective .invalid agreed
  | .notConcluded => return .defective .notConcluded agreed
  | _ => return .binding agreed

private def Book.qualify [DecidableEq Key] [DecidableEq Party] (b : Book Key Party Item)
    (r : Future.Right Key Party Item) (ground : Ground) (release : Release Key) (p : Proposal Key Party)
    (asOf : Moment) : Except Problem (Proposal Key Party) := do
  if let .defective why _ := ground then
    if release.instrument == .bilateralAct || release.instrument == .court then throw (.form .specialLaw)
    return {p with formBarrier := some why}
  if release.instrument == .bilateralAct then
    if let some facts := b.actForm r.claim.id then
      let .notBefore signed := release.clock | throw (.form .chronology)
      if facts.agreed != signed then throw (.form .chronology)
      if facts.publicity matches .specialRule then throw (.form .specialLaw)
      let q ← (facts.review r.contract p asOf).mapError Problem.form
      let barrier ← q.status.barrier.mapError Problem.form
      return {p with formBarrier := barrier}
  return p

private def Position.fromAccount [DecidableEq Party] (p : Position Key Party Item) (a : Account Key Party face)
    (initial old newHolder : Party) (collected : Except Problem Turnover) : Position Key Party Item :=
  let amount := fun who => (if a.holder == who then a.holderBalance else 0)+(if initial == who then a.retained else 0)
  {p with finding := some a.finding,holder := some a.holder,original := amount old,assigned := amount newHolder,
          elsewhere := a.remaining-amount old-amount newHolder,discharged := a.discharged,
          byIdentity := a.byIdentity,actuallyReceived := a.receivedBy newHolder,collected}

def Book.dealFor [DecidableEq Key] [DecidableEq Party] (b : Book Key Party Item)
    (right : Key) (ground : Ground) (price : Option (Consideration Item)) (cut asOf : Moment) :
    Except Problem (Option (Future.Deal Key Party Item × Release Key)) := do
  let c := b.contract
  match ground with
    | .notAgreed => pure none
    | .binding agreed | .defective _ agreed => do
      let some p := price | throw .considerationEvidence
      let release ← c.release b.facts right agreed cut asOf p
      let d : Future.Deal Key Party Item := {
        id := c.id,assignor := c.assignor,assignee := c.assignee,agreed,
        description := c.description,clock := release.clock,statute := c.statute}
      pure (some (d,release))

private def Book.position [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (r : Future.Right Key Party Item) (ground : Ground) (price : Option (Consideration Item)) (cut asOf : Moment) :
    Except Problem (Position Key Party Item) := do
  let c := b.contract
  let initial : Position Key Party Item := {
    right := r.claim.id,debtor := r.claim.debtor,item := r.claim.item,stage := .beforeAgreement,instrument := none}
  let compiled ← b.dealFor r.claim.id ground price cut asOf
  if let some source := b.upstream r.claim.id then
    if !r.matchesOpening source || source.proposal.move.toParty != c.assignor then throw (.future .differentSource)
    if source.completeThrough.before cut then throw .incompleteHistory
    let prior := {source with
      notices := source.notices++b.history.notices,proofs := source.proofs++b.history.proofs,payments := source.payments++b.history.payments}
    let (stage,chain,mechanism) ← match compiled with
      | none => pure (if cut.before r.arose then Future.Stage.notArisen else .beforeAgreement, {base := prior}, none)
      | some (d,release) => do
        let (stage,series) ← (d.afterPurchase r prior b.history.register cut asOf (b.limits r.claim.id)).mapError Problem.future
        let next ← series.subsequent.mapM (fun x => do return {x with proposal := ← b.qualify r ground release x.proposal asOf})
        pure (stage,{series with subsequent := next},some release.instrument)
    if stage == .awaitingTransfer && mechanism == some .priceUnknown then throw .priceEvidence
    let pos := {initial with stage,instrument := mechanism}
    if stage == .notArisen then return pos
    let state ← (chain.atTime cut).mapError Problem.core
    let collected := pairTurnover state c.id r.claim.id c.assignor c.assignee c.collections b.evidence asOf
    let report := pos.fromAccount state.account prior.claim.creditor c.assignor c.assignee collected
    let disposition := (state.stages.find? (fun x => x.proposal.id == c.id)).map ClaimTransfer.Stage.finding
    return {report with finding := disposition}
  let (snap,mechanism) ← match compiled with
    | none => do
      let s ← (r.beforeAgreement b.history c.id c.assignee cut asOf).mapError Problem.future
      pure (s,none)
    | some (d,release) => do
      let s ← (d.atTime r b.history cut asOf (b.limits r.claim.id)).mapError Problem.future
      let file ← s.file.mapM (fun f => do
        if !(s.stage matches .identified ..) then return f
        return {f with proposal := ← b.qualify r ground release f.proposal asOf})
      pure ({s with file},some release.instrument)
  if snap.stage == .awaitingTransfer && mechanism == some .priceUnknown then throw .priceEvidence
  let pos := {initial with stage := snap.stage,instrument := mechanism}
  let some doc := snap.file | return pos
  let f := {doc with collectionRule := c.collections}
  let s ← (f.atTime cut).mapError Problem.core
  return pos.fromAccount s f.claim.creditor c.assignor c.assignee (turnover s f b.evidence asOf)

def Book.opening [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (cut asOf : Moment) : Except Problem (Ground × Option (Consideration Item)) := do
  let c := b.contract
  if asOf.before cut then throw .chronology
  if b.facts.completeThrough.before asOf || b.history.register.completeThrough.before asOf then throw .incompleteHistory
  if c.assignor == c.assignee then throw .parties
  if (b.rights.map (fun r => r.claim.id)).eraseDups.length != b.rights.length then throw (.future .conflictingRights)
  let signed := c.mutual b.facts.declarations c.document .contract cut
  let ground ← match signed with | none => pure .notAgreed | some atTime => b.formation atTime asOf
  let p ← signed.mapM (fun agreed => c.consideration b.facts agreed cut asOf)
  return (ground,p)

/-- Один расчёт встречного предоставления по договору, даже когда в его
предмет входят несколько требований. Платёж по цене уступки не проводится
в журнале исполнения первоначального должника. -/
def Book.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (cut asOf : Moment) : Except Problem (Statement Key Party Item) := do
  let c := b.contract
  let (ground,p) ← b.opening cut asOf
  let positions ← b.rights.mapM (fun r => b.position r ground p cut asOf)
  let mut payable := p
  if let .proceeds item share := c.basis then
    if positions.any (fun s => s.actuallyReceived > 0 && s.item != item) then throw .mixedUnits
    let actual := positions.foldl (fun n s => n+s.actuallyReceived) 0
    payable := p.map (fun price => {price with total := some (share.share actual)})
  return ⟨ground,if ground matches .binding _ then payable else none,positions⟩

def Book.priceDuty [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (cut asOf : Moment) (perform : Item → Nat → Act) (dueOnly := false) :
    Except Problem (Option (Obligation Party Act)) := do
  let price ← match b.contract.basis with
    | .proceeds .. => (b.atTime cut asOf).map Statement.consideration
    | _ => do
      let (ground,p) ← b.opening cut asOf
      pure (if ground matches .binding _ then p else none)
  let some p := price | return none
  if p.balance == some 0 then return none
  if dueOnly then
    let some due := b.contract.considerationDue | throw .considerationEvidence
    if cut.before due then return none
  p.duty b.contract.assignee b.contract.assignor perform

def Book.rightAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (right : Key) (cut asOf : Moment) : Except Problem (Position Key Party Item) := do
  let (ground,price) ← b.opening cut asOf
  let some r := b.rights.find? (fun s => s.claim.id == right) | throw (.future .differentSource)
  b.position r ground price cut asOf

def Book.forwardDuty [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : Book Key Party Item)
    (right : Key) (cut asOf : Moment) (perform : Item → Nat → Act) : Except Problem (Option (Obligation Party Act)) := do
  let p ← b.rightAt right cut asOf
  let total ← p.collected
  return Money.paymentDuty b.contract.assignor b.contract.assignee (perform p.item) (← total.balance)

end Obligations.ClaimTransfer.Bargain
