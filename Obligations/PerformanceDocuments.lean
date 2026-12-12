import Obligations.Discharge

/-! Гл. 6, § 2. Документы при исполнении и презумпция по п. 2 ст. 408.
Нахождение оригинала у должника не записывается как движение денег. -/
namespace Obligations.Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
open Damages (Issue)
variable {Key Party : Type}

structure Instrument (Key Party : Type) where
  target : Target Key Party
  id : Key
  issuer : Party
  givenTo : Party
  issued : Moment
  secures : Extent
  issuedAsDebtDocument : Evidence
  deriving DecidableEq

def Instrument.valid [DecidableEq Party] (i : Instrument Key Party) (when asOf : Moment) :=
  Delay.together [some (!when.before i.issued && i.issuer == i.target.debtor && i.givenTo == i.target.creditor),
    i.issuedAsDebtDocument.atTime asOf]

structure Custody (Key Party : Type) where
  doc : Instrument Key Party
  holder : Party
  observed : Moment
  /-- Установлено владение подлинным оригиналом на эту дату. -/
  possessesOriginal : Evidence
  deriving DecidableEq

structure Rebuttal (Key Party : Type) where
  target : Target Key Party
  instrument : Key
  observed : Moment
  part : Portion
  /-- Оценка доказательств того, что эта часть долга оставалась открытой
  при удостоверенном нахождении документа у должника. -/
  remainedOpen : Evidence
  deriving DecidableEq

structure ProofAccount where
  recordedBalance : Nat
  presumedExtinguished : Nat
  unexcluded : Nat
  /-- Из презюмируемой части, по которой представлены ещё не оценённые возражения. -/
  contested : Nat
  balanced : presumedExtinguished + unexcluded = recordedBalance
  contestedWithin : contested ≤ presumedExtinguished

/-- Неоспоренная презумпция, оспариваемая часть и остаток вне презумпции
разбивают именно остаток, уже уменьшенный на проведённые исполнения. -/
theorem ProofAccount.partition (a : ProofAccount) :
    (a.presumedExtinguished - a.contested) + a.contested + a.unexcluded = a.recordedBalance := by
  have := a.contestedWithin
  have := a.balanced
  omega

private def inside (small big : Portion) := big.lo ≤ small.lo && small.hi ≤ big.hi && small.lo ≤ small.hi

structure Assessment where
  lower : ProofAccount
  upper : ProofAccount

def Assessment.unexcluded (a : Assessment) : Delay.Bounds := ⟨a.lower.unexcluded,a.upper.unexcluded⟩

private def countParts [DecidableEq Key] [DecidableEq Party] (c : Delay.Case Key Party)
    (requested : Portion) (pieces disputed undisputed : List Portion) (cut asOf : Moment) :
    Except (Issue Key) ProofAccount := do
  let opening ← c.position requested cut asOf
  let mut uncontested := 0
  let mut contested := 0
  for p in pieces do
    let n := (← c.position p cut asOf).outstanding
    if disputed.any (·.has p.lo) && !undisputed.any (·.has p.lo) then contested := contested+n
    else uncontested := uncontested+n
  let total := uncontested + contested
  if h : total ≤ opening.outstanding then
    return ⟨opening.outstanding,total,opening.outstanding-total,contested,by omega,by dsimp [total]; omega⟩
  throw .scope

/-- Имеет значение первоначальный документ именно об этой обязанности.
Презумпция действует с доказанного наблюдения и в остающихся пределах.
Доказывание иного по одному участку не снимает её по остальным. -/
def Book.assess [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party)
    (observations : List (Custody Key Party)) (rebuttals : List (Rebuttal Key Party))
    (cut asOf : Moment) (extent := Extent.whole) : Except (Issue Key) Assessment := do
  let d ← b.findDuty k
  let c ← b.history k cut asOf
  let requested ← d.range extent
  let mut presumed := []
  let mut disputed := []
  let mut undisputed := []
  let relevant := observations.filter (fun o => o.doc.target == k && !cut.before o.observed)
  for o in relevant.eraseDups do
    if o.observed.before d.case.schedule.opens then continue
    if o.holder != k.debtor || o.doc.valid o.observed asOf != some true || o.possessesOriginal.atTime asOf != some true then continue
    if relevant.any (fun y => y.doc.id == o.doc.id && (y.doc != o.doc ||
        (y.observed == o.observed && y.holder != o.holder && y.possessesOriginal.atTime asOf == some true))) then
      throw (.conflictingEntry o.doc.id)
    let p ← d.range o.doc.secures
    let mut rebutted := []
    let mut challenged := []
    for r in rebuttals do
      if r.target != k || r.instrument != o.doc.id || r.observed != o.observed then continue
      if !inside r.part p then throw .scope
      match r.remainedOpen.atTime asOf with
      | some true => rebutted := r.part :: rebutted
      | none => challenged := r.part :: challenged
      | some false => pure ()
    let kept := p.pieces (rebutted ++ challenged) (fun i => !rebutted.any (·.has i))
    presumed := kept ++ presumed
    disputed := kept.filter (fun s => challenged.any (·.has s.lo)) ++ disputed
    undisputed := kept.filter (fun s => !challenged.any (·.has s.lo)) ++ undisputed
  let pieces := requested.pieces (presumed ++ disputed ++ undisputed) (fun i => presumed.any (·.has i))
  -- Если факт платежа спорен, допустимые остатки различаются. Нахождение
  -- оригинала способно дать определённый вывод по обоим вариантам.
  let resolve := fun outcome => {c with ends := c.ends.map (fun e =>
    if (e.established.atTime asOf).isNone then {e with established := .decided outcome asOf} else e)}
  return ⟨← countParts (resolve true) requested pieces disputed undisputed cut asOf,
          ← countParts (resolve false) requested pieces disputed undisputed cut asOf⟩

/-- Повтор одного наблюдения о нахождении оригинала сохраняет оценку. -/
theorem Book.repeatedCustody [DecidableEq Key] [DecidableEq Party] (book : Book Key Party)
    (key : Target Key Party) (obs : Custody Key Party) (rs : List (Rebuttal Key Party))
    (cut asOf : Moment) (extent : Extent) :
    book.assess key [obs, obs] rs cut asOf extent = book.assess key [obs] rs cut asOf extent := by
  by_cases relevant : (obs.doc.target == key && !cut.before obs.observed) = true
  · simp [Book.assess, relevant, List.eraseDups, List.eraseDups.loop]
  · simp [Book.assess, relevant]

/-- Ответ на конкретное требование о документе. Предоставление означает
надлежащий документ на всю рассматриваемую часть, с необходимой надписью. -/
inductive Response where
  | awaiting | given (known : Moment) | refused (known : Moment) | disputed
  deriving DecidableEq

private def Response.fact (r : Response) (given : Bool) (asOf : Moment) : Option Bool :=
  match r with
  | .awaiting => some false
  | .given t | .refused t =>
    if asOf.before t then none else some (given == (r matches .given _))
  | .disputed => none

inductive Acceptance (Key : Type) where
  | offered | operation (id : Key) | scheduledPayment
  deriving DecidableEq

structure Exchange (Key Party : Type) where
  target : Target Key Party
  receiptBarrier : Key
  instrumentBarrier : Key
  when : Moment
  extent : Extent
  /-- Установлены предложение на согласованных условиях и готовность исполнить. -/
  properTender : Evidence
  accepted : Acceptance Key
  requestedReceipt : Evidence
  receipt : Response
  doc : Option (Instrument Key Party) := none
  returnPossible : Evidence := .pending
  returned : Response := .awaiting
  endorsement : Evidence := .pending
  noteInReceipt : Response := .awaiting
  /-- Оценка обязанности вернуть оригинал при исполнении только части
  удостоверенного им остатка, если такой вопрос возникает в конкретном деле. -/
  returnOnPartial : Evidence := .pending
  prevents : Evidence
  /-- Более позднее надлежащее подтверждение принятой суммы. -/
  receiptCured : Option (Moment × Evidence) := none
  /-- Более поздний возврат оригинала или надлежащая отметка о невозможности. -/
  instrumentCured : Option (Moment × Evidence) := none

structure PaperDuties where
  receipt : Option Bool
  returnOriginal : Option Bool
  noteImpossibility : Option Bool
  deriving DecidableEq

structure ExchangeResult (Key Party : Type) where
  duties : PaperDuties
  history : Delay.Case Key Party

private def Exchange.acceptance [DecidableEq Key] [DecidableEq Party] (x : Exchange Key Party) (b : Book Key Party)
    (c : Delay.Case Key Party) (d : Duty Key Party) (p : Portion) (asOf : Moment) : Except (Issue Key) (Option Bool) := do
  let n := p.hi-p.lo
  if n == 0 then return some false
  match x.accepted with
  | .offered => return some false
  | .scheduledPayment =>
    let paid := (c.schedule.paid.filter (·.when == x.when)).foldl (fun a row => a+row.amount) 0
    if paid < n then throw .scope
    if c.ends.any (fun e => e.ref == c.schedule.ref && e.when == x.when &&
        max e.part.lo p.lo < min e.part.hi p.hi && e.established.atTime asOf != some false) then throw .chronology
    let before ← c.position p x.when asOf .beforeEvent
    let after ← c.position p x.when asOf
    if before.outstanding != n || after.outstanding != 0 then throw .scope
    return some true
  | .operation id =>
    let some row := b.records.find? (fun r => r.target == x.target && r.id == id && r.when == x.when) | throw .scope
    if !(row.ground matches .performance ..) || !inside p (← d.range row.extent) then throw .scope
    let docs := b.proofs.filter (fun q => q.target == x.target && q.operation == id)
    let rows := c.ends.filter (fun e => e.ref == c.schedule.ref && e.reason == .performance &&
      e.when == x.when && (e.id == id || docs.any (fun q => q.id == e.id)))
    let confirmed := rows.filter (fun e => e.established.atTime asOf == some true)
    if p.covered (confirmed.map (·.part)) == n then return some true
    if p.covered (rows.map (·.part)) < n then return some false
    return none

/-- Обязанности оформить уже принятое исполнение и защита при отказе в
одновременной выдаче документов опираются на одни факты. Устранение
препятствия закрывает период просрочки по правилам главы 5. -/
def Exchange.apply [DecidableEq Key] [DecidableEq Party] (x : Exchange Key Party) (b : Book Key Party)
    (cut asOf : Moment) : Except (Issue Key) (ExchangeResult Key Party) := do
  let d ← b.findDuty x.target
  let c ← b.history x.target cut asOf
  if cut.before x.when then return ⟨⟨some false,some false,some false⟩,c⟩
  if x.receiptBarrier == x.instrumentBarrier then throw .scope
  if [x.receiptCured,x.instrumentCured].any (fun v => v.any (fun z => z.1.before x.when)) then throw .chronology
  let p ← d.range x.extent
  let accepted ← x.acceptance b c d p asOf
  let requested := x.requestedReceipt.atTime asOf
  let mut needsDoc := some false
  if let some doc := x.doc then
    if doc.target != x.target then throw .scope
    let original ← d.range doc.secures
    let covered : Portion := ⟨max original.lo p.lo,min original.hi p.hi⟩
    if covered.lo < covered.hi then
      let allDebt := (← c.position original x.when asOf .beforeEvent).outstanding
      let tendered := (← c.position covered x.when asOf .beforeEvent).outstanding
      needsDoc := Delay.together [doc.valid x.when asOf,
        if allDebt == tendered then some true else x.returnOnPartial.atTime asOf]
  let possible := x.returnPossible.atTime asOf
  let given := x.returned.fact true asOf
  let note := x.noteInReceipt.fact true asOf
  let noted := Delay.together [needsDoc,possible.map (!·),note]
  let inscribed := Delay.together [needsDoc,given,x.endorsement.atTime asOf]
  let confirmed := anyOf [x.receipt.fact true asOf,inscribed,noted]
  let mustNote := Delay.together [needsDoc,possible.map (!·)]
  let cured := fun (v : Option (Moment × Evidence)) =>
    (v.filter (fun z => !cut.before z.1)).elim (some false) (fun z => z.2.atTime asOf)
  let alsoReceipt := Delay.together [needsDoc,anyOf [possible.map (!·),x.endorsement.atTime asOf]]
  let nowNoted := anyOf [noted,Delay.together [mustNote,cured x.instrumentCured]]
  let remaining := fun (required supplied : Option Bool) => Delay.together [accepted,required,supplied.map (!·)]
  let duties := PaperDuties.mk (remaining (anyOf [requested,mustNote])
      (anyOf [confirmed,cured x.receiptCured,Delay.together [alsoReceipt,cured x.instrumentCured]]))
    (remaining (Delay.together [needsDoc,possible]) (anyOf [given,cured x.instrumentCured])) (remaining mustNote nowNoted)
  let barrier := fun (id : Key) (paper : Delay.Paper) (ends : Option (Moment × Evidence)) => {
    ref := c.schedule.ref,id,actor := x.target.creditor,receivesAs := Delay.Reception.creditor,
    part := p,starts := x.when,established := x.properTender,ends,ground := Delay.Ground.paper paper,
    otherwiseAble := x.properTender,preventsPerformance := x.prevents : Delay.Barrier Key Party}
  let a := barrier x.receiptBarrier (.receipt x.requestedReceipt (finding (x.receipt.fact false asOf) asOf) (finding confirmed asOf))
    x.receiptCured
  let z := barrier x.instrumentBarrier (.debtInstrument (finding needsDoc asOf) x.returnPossible
    (finding (x.returned.fact false asOf) asOf) (finding (x.noteInReceipt.fact false asOf) asOf)) x.instrumentCured
  let alternatives := x.instrumentCured.toList.map (fun (atTime,proof) =>
    (atTime,finding (Delay.together [alsoReceipt,proof.atTime asOf]) asOf))
  return ⟨duties,{c with barriers := ({a with otherEnds := alternatives} :: z :: c.barriers).eraseDups}⟩

end Obligations.Discharge
