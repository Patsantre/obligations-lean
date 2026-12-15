import Obligations.Discharge

/-! Сарбаш, гл. 6, § 9, с. 325–327. Одно установленное семейство требований
одного кредитора к одному должнику. Отдельно задаются дата оценки и дата,
на которую известны доказательства возражений и исполнения. -/
namespace Obligations.Forgiveness
open Discharge
open Damages (Issue)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Party : Type}

private def later (x y : Moment) := if x.before y then y else x
private def earlier (x y : Moment) := if x.before y then x else y

inductive Status where
  | noRelease | notYetEffective | objected | ineffective | conditionOpen | conditionFailed
  | presumed | confirmed | noOutstanding
  deriving DecidableEq

private def Notice.assent [DecidableEq Party] (n : Notice Party) (id : String) (key : Key Party)
    (received asOf : Moment) : Except (Issue String) Status := do
  if received.before n.sent || n.replyUntil.before received then throw .chronology
  let last := earlier n.replyUntil asOf
  let relevant := n.objections.filter (fun o => o.release == id && o.sender == key.debtor &&
    o.addressedTo == key.creditor && !o.sent.before received && !last.before o.sent)
  match Discharge.anyOf (relevant.map (fun o => o.dispatched.atTime asOf)) with
  | some true => return .objected
  | none => throw (.factNeeded id)
  | some false =>
    if n.checkedThrough.before last then throw .incomplete
    return if asOf.before n.replyUntil then .presumed else .confirmed

def Release.permitted (a : Release Party) (asOf : Moment) : Option Bool :=
  let gift := Discharge.anyOf [(a.donativeIntent.atTime asOf).map (!·),a.giftPermitted.atTime asOf]
  Delay.together [a.creditorAssented.atTime asOf,a.otherwiseValid.atTime asOf,
    a.thirdPartyRightsIntact.atTime asOf,gift]

theorem infringedRightsPreventRelease (a : Release Party) (asOf : Moment)
    (infringed : a.thirdPartyRightsIntact.atTime asOf = some false) :
    a.permitted asOf = some false := by simp [Release.permitted,Delay.together,infringed]

/-- Дата полного исполнения денежного долга. Прощение, зачёт и иные
самостоятельные основания прекращения не засчитываются как платёж по условию. -/
def fullPayment [DecidableEq Party] (base : Book String Party) (key : Key Party) (cut asOf : Moment) :
    Except (Issue String) (Option Moment) := do
  let d ← base.findDuty key
  let rows ← base.performanceCredits key .whole cut asOf
  if d.case.schedule.units == 0 || rows.foldl (fun n row => n+row.amount) 0 != d.case.schedule.units then return none
  return rows.foldl (fun last row => some (last.elim row.when (later row.when))) none

private def moneyLegs [DecidableEq Party] (base : Book String Party) (id : String) (family : List (Key Party))
    (m : MoneyParts Party) (amount : Nat) (when asOf : Moment) : Except (Issue String) (List (Leg String Party)) := do
  let keys := [m.costs,m.interest,some m.principal,m.sanction].filterMap (fun k => k)
  if keys.eraseDups.length != keys.length || !family.all keys.contains || !keys.all family.contains then throw .scope
  let balance := fun (k : Option (Key Party)) => k.elim (pure 0) (fun k => base.remaining k when asOf)
  let d := PaymentComponents.Debt.mk (← balance m.costs) (← balance m.interest)
    (← balance (some m.principal)) (← balance m.sanction)
  let rest := (d.settle amount m.order).remaining
  let slots := [(m.costs,d.costs-rest.costs),(m.interest,d.useInterest-rest.useInterest),
    (some m.principal,d.principal-rest.principal),(m.sanction,d.delayInterest-rest.delayInterest)]
  let mut legs := []
  for (slot,qty) in slots do
    let some k := slot | continue
    let mut want := qty
    let h ← base.history k when asOf
    for part in ← h.openParts h.whole when asOf do
      if want == 0 then break
      let take := min want (part.hi-part.lo)
      legs := ⟨k,.part ⟨part.lo,part.lo+take⟩,some (id ++ "/" ++ toString part.lo)⟩ :: legs
      want := want-take
    if want != 0 then throw .scope
  return legs.reverse

structure Result (Party : Type) where
  status : Status
  effective : Option Moment
  book : Book String Party

private def Release.activation [DecidableEq Party] (a : Release Party) (base : Book String Party)
    (cut asOf : Moment) : Except (Issue String) (Status × Option Moment) := do
  if asOf.before cut then throw .chronology
  let stop := fun status => (status, none)
  if a.statement != .release then return stop .noRelease
  let (start,consent) ← match a.formation with
    | .signed when vote => do
      if cut.before when then pure (when,Status.notYetEffective)
      else match vote.atTime asOf with
        | some true => pure (when,Status.confirmed)
        | some false => pure (when,Status.ineffective)
        | none => throw (.factNeeded a.id)
    | .byNotice n => do
      match n.delivery.day with
      | none => pure (n.sent,Status.notYetEffective)
      | some day =>
        let when := Moment.mk day n.order
        if cut.before when then pure (when,Status.notYetEffective)
        else match n.receivedAsStated.atTime asOf with
          | some true => pure (when,← n.assent a.id a.main when asOf)
          | some false => pure (when,Status.notYetEffective)
          | none => throw (.factNeeded a.id)
  if consent != .presumed && consent != .confirmed then return stop consent
  match a.permitted asOf with
  | some false => return stop .ineffective
  | none => throw (.factNeeded a.id)
  | some true => pure ()
  let family := a.main :: a.accessories
  if a.main.debtor == a.main.creditor || family.any (fun k =>
      k.debtor != a.main.debtor || k.creditor != a.main.creditor) then throw .scope
  let mut effective := start
  if let some (condition,byTime) := a.conditionalOnPayment then
    if condition.debtor != a.main.debtor || condition.creditor != a.main.creditor then throw .scope
    let some paid ← fullPayment base condition (earlier cut byTime) asOf
      | return stop (if cut.before byTime then .conditionOpen else .conditionFailed)
    effective := later start paid
  return (consent, some effective)

private def Release.post [DecidableEq Party] (a : Release Party) (base : Book String Party) (cut asOf : Moment) :
    Except (Issue String) (Result Party) := do
  let b := base.throughDate cut
  let stop := fun status => Result.mk status none b
  let (consent, date) ← a.activation base cut asOf
  let some effective := date | return stop consent
  let family := (a.main :: a.accessories).eraseDups
  let requested := match a.coverage with
    | .named legs => legs
    | _ => family.map (fun k => Leg.mk k .whole none)
  for leg in requested do
    if !family.contains leg.target then throw .scope
    let duty ← base.findDuty leg.target
    let scope ← duty.range leg.extent
    let h ← base.history leg.target effective asOf
    if a.conditionalOnPayment.any (fun x => x.1 == leg.target) then continue
    let before ← if h.schedule.opens == effective then pure (scope.hi - scope.lo)
      else (h.position scope effective asOf .beforeEvent).map (·.outstanding)
    let now ← h.position scope effective asOf
    if before != now.outstanding then throw .chronology
  let legs ← match a.coverage with
    | .wholeFamily => pure (family.map (fun k => ⟨k,.whole,none⟩))
    | .named parts => do
      if parts.isEmpty then throw .scope
      pure parts.eraseDups
    | .sum amt m => do
      if m.principal != a.main then throw .scope
      moneyLegs base a.id family m amt effective asOf
  let pact : Pact String Party := {
    id := a.id,left := a.main.creditor,right := a.main.debtor,
    effective,leftAssented := a.creditorAssented,rightAssented := finding (some true) asOf,
    lawful := finding (a.permitted asOf) asOf,consistentWithNature := a.otherwiseValid,legs,fromRelease := true}
  if legs.isEmpty then return stop .noOutstanding
  pact.validate base
  let mut live := false
  for leg in legs do
    if (← base.remaining leg.target effective asOf leg.extent) > 0 then live := true
  if !live then return stop .noOutstanding
  if base.pacts.any (·.id == a.id) then throw (.conflictingEntry a.id)
  return ⟨consent,some effective,{b with pacts := pact :: b.pacts}⟩

/-- Две встречные взаимозависимые оговорки подписаны в одном соглашении.
При недействительности любой оговорки обе обязанности остаются в книге.
Частичная действительность требует отдельного толкования условий. -/
private def postMutual [DecidableEq Party] (id : String) (a z : Release Party) (base : Book String Party)
    (cut asOf : Moment) : Except (Issue String) (Result Party) := do
  let .signed date _ := a.formation | throw .scope
  let .signed other _ := z.formation | throw .scope
  if date != other || a.main.debtor != z.main.creditor || a.main.creditor != z.main.debtor ||
      a.conditionalOnPayment.isSome || z.conditionalOnPayment.isSome then throw .scope
  -- Обе оговорки образуют одну проводку. Их локальные имена не резервируют
  -- идентификаторы самостоятельных соглашений в общей книге.
  let first ← ({a with id} : Release Party).post base cut asOf
  let second ← ({z with id} : Release Party).post base cut asOf
  let stop := fun status => Result.mk status none (base.throughDate cut)
  if cut.before date then return stop .notYetEffective
  if first.status == .ineffective || second.status == .ineffective then return stop .ineffective
  if first.status == .noOutstanding && second.status == .noOutstanding then return stop .noOutstanding
  if first.status != .confirmed || second.status != .confirmed then throw (.factNeeded id)
  let x :: _ := first.book.pacts | throw .scope
  let y :: _ := second.book.pacts | throw .scope
  if base.pacts.any (·.id == id) then throw (.conflictingEntry id)
  let combined := {x with id,legs := x.legs ++ y.legs}
  combined.validate base
  return ⟨.confirmed,some date,{first.book with pacts := combined :: base.pacts}⟩

private def Document.post [DecidableEq Party] (doc : Document Party String)
    (b : Book String Party) (cut asOf : Moment) :=
  match doc with
  | .single a => a.post b cut asOf
  | .mutual id a z => postMutual id a z b cut asOf

/-- Для условного прощения важен день полной оплаты. Последующее при
пересчёте прощение части этого долга может исключить такую оплату.
Поэтому условие проверяем ещё раз по книге в момент проводки. -/
private def Document.orderDate [DecidableEq Party] (doc : Document Party String)
    (b : Book String Party) (cut asOf : Moment) : Except (Issue String) Moment := do
  match doc with
  | .single a =>
    let (_, effective) ← a.activation b cut asOf
    return effective.getD cut
  | .mutual _ a _ =>
    let .signed date _ := a.formation | throw .scope
    return date

/-- Пересчёт из исходных документов в порядке их действия. Ранее рассчитанные
денежные части заменяются, а платежи и соглашения по другим основаниям сохраняются. -/
private def Document.apply [DecidableEq Party] (doc : Document Party String)
    (b : Book String Party) (cut asOf : Moment) : Except (Issue String) (Result Party) := do
  if asOf.before cut then throw .chronology
  if b.releases.any (fun old => old.id == doc.id && old != doc) then throw (.conflictingEntry doc.id)
  let docs := (doc :: b.releases).eraseDups
  let priorIds := b.releases.map Document.id
  let source := {b with pacts := b.pacts.filter (fun p => !(p.fromRelease && priorIds.contains p.id)), releases := []}
  if source.pacts.any (·.id == doc.id) then throw (.conflictingEntry doc.id)
  let dated : List (Moment × Document Party String) ← docs.mapM fun d => do return (← d.orderDate source cut asOf, d)
  let ordered := dated.foldr (Delay.orderedInsert (fun x y => x.1.before y.1)) []
  let mut book := source
  let mut status := Status.noRelease
  let mut effective := none
  for (_, d) in ordered do
    let r ← d.post book cut asOf
    book := r.book
    if d.id == doc.id then
      status := r.status
      effective := r.effective
  return ⟨status, effective, {book with releases := docs}⟩

def Release.apply [DecidableEq Party] (a : Release Party) (base : Book String Party) (cut asOf : Moment) :=
  (Document.single a).apply base cut asOf

def mutualRelease [DecidableEq Party] (id : String) (a z : Release Party) (base : Book String Party)
    (cut asOf : Moment) :=
  (Document.mutual id a z).apply base cut asOf

end Obligations.Forgiveness
