import Obligations.ContractTransfer

/-! Состояние двустороннего договора по одному соглашению и фактическим
исполнениям обеих сторон. По каждому предмету сохраняется его единица измерения. -/
namespace Obligations.ContractTransfer
open Surety (Moment)
variable {Key Party Item Act : Type}

structure CreditPosition (Key Party Item : Type) where
  id : Key
  item : Item
  holder : Option Party
  remaining : Nat
  discharged : Nat
  toForward : Nat
  installment : Option (Obligation Party (Item × Nat))
  byIdentity : Nat := 0

structure DutyPosition (Key Party Item : Type) where
  id : Key
  item : Item
  mode : Option DebtAssumption.Mode
  remaining : Nat
  credited : List (Moment × Nat)
  againstOriginal : Option (Obligation Party (Item × Nat))
  againstIncoming : Option (Obligation Party (Item × Nat))

structure Statement (Key Party Item : Type) where
  decision : Decision Key
  credits : List (CreditPosition Key Party Item)
  duties : List (DutyPosition Key Party Item)
  /-- Стороны действующих договорных правомочий. Для списания банком
  требуется также соответствующее основание в отношениях с банком. -/
  powers : List (Power Key Party)

private def Case.creditPosition [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Decision Key) (x : Credit Key Party Item) (cut asOf : Moment) :
    Except Issue (CreditPosition Key Party Item) := do
  let claim := x.origin.claim
  let some f ← c.creditFile x d.disposition cut asOf (d.voidFor claim.id)
    | return ⟨claim.id,claim.item,none,0,0,0,none,0⟩
  let s ← (f.atTime cut).mapError Issue.ledger
  let status := x.origin.exercise.onDay cut.day
  if status == .evidenceMissing && s.remaining > 0 then throw (.debt .evidence)
  let retainedOnly := s.holderBalance == 0 && s.retained > 0
  let holder := if retainedOnly then claim.creditor else s.holder
  let due := if status != .enforceable then 0 else if retainedOnly then s.retained else s.holderBalance
  return ⟨claim.id,claim.item,if s.remaining == 0 then none else some holder,s.remaining,s.discharged,
    s.toForward,(if holder == claim.debtor then none else claim.duty holder due Prod.mk),s.byIdentity⟩

private def Case.debtAt [DecidableEq Key] (c : Case Key Party Item) (d : Decision Key)
    (x : Duty Key Party Item) (stamp : Moment) : DebtAssumption.Decision := Id.run do
  let old : DebtAssumption.Decision := {finding := .notYetEffective}
  let some start := d.disposition | return old
  let id := x.source.claim.id
  if stamp.before start || !d.moves id || c.retainedRent.contains id then return old
  let joint := d.leaseWithoutConsent && x.useReceived.any (·.before start)
  return ⟨.transferred,if joint then .solidary else .replacement,some start,some start,false⟩

private def Case.dutyPosition [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (d : Decision Key) (x : Duty Key Party Item) (cut : Moment) :
    Except Issue (DutyPosition Key Party Item) := do
  let source := x.source
  let claim := source.claim
  if cut.before source.time then
    if !source.includeOpening then throw .incomplete
    return ⟨claim.id,claim.item,none,0,[],none,none⟩
  let r := {c.agreement.ref with debt := claim.id}
  let (s,v) ← (source.run r c.performance c.carriedCapacity (fun time => .ok (c.debtAt d x time)) cut).mapError Issue.debt
  let file : DebtAssumption.File Key Party Item :=
    {debt := source,agreement := {c.agreement with ref := r},facts := c.facts,pleas := c.pleas}
  let installment := fun who owes => do
    if !owes then return none
    let status := file.statusFor who cut v.effective
    if status == .evidenceMissing && s.account.remaining > 0 then throw (Issue.debt .evidence)
    return Money.paymentDuty who r.creditor (Prod.mk claim.item) (if status == .enforceable then s.account.remaining else 0)
  return ⟨claim.id,claim.item,some v.mode,s.account.remaining,s.credited.reverse,
    ← installment r.original v.mode.owesOriginal,← installment r.incoming v.mode.owesIncoming⟩

def Case.statement [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) : Except Issue (Statement Key Party Item) := do
  let decision ← c.assess cut asOf
  let credits ← c.source.credits.mapM (fun x => c.creditPosition decision x cut asOf)
  let duties ← c.source.duties.mapM (fun x => c.dutyPosition decision x cut)
  let r := c.agreement.ref
  let mut powers := []
  for p in c.source.powers do
    if cut.before p.starts || p.ends.any (·.before cut) then continue
    let moved := decision.moves p.id
    let who := fun party => if moved && party == r.original then r.incoming else party
    if let .directDebit debt := p.kind then
      let some line := duties.find? (·.id == debt) | throw .inventory
      let owes := if moved then DebtAssumption.Mode.owesIncoming else DebtAssumption.Mode.owesOriginal
      if !line.mode.any owes then continue
    powers := {p with holder := who p.holder,against := who p.against} :: powers
  return ⟨decision,credits,duties,powers.reverse⟩

/-- Проверка п. 3 ст. 328 для отделимых единиц работы с одинаковой ценой и
сроком оплаты, заданным в исходном требовании. Ко дню иска важна совокупная
уже зачтённая оплата. Заказчик принял работы, указанные в выписке.
Другие возражения и специальные договорные отступления оцениваются отдельно. -/
def Case.priceUnder328 [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (price work : Key) (rate requested : Nat) (cut asOf : Moment) :
    Except Issue (ReciprocalPerformance.JudicialResult (Obligation Party (Item × Nat))) := do
  let s ← c.statement cut asOf
  let some p := s.credits.find? (·.id == price) | throw .scope
  let some w := s.duties.find? (·.id == work) | throw .scope
  let some credit := c.source.credits.find? (·.origin.claim.id == price) | throw .scope
  let some duty := c.source.duties.find? (·.source.claim.id == work) | throw .scope
  let units := duty.source.claim.quantity
  if !credit.origin.claim.monetary || duty.source.claim.monetary || !duty.source.includeOpening ||
      credit.origin.claim.quantity != units * rate then throw .qualification
  if requested == 0 || p.remaining < requested then return .outsideBalance
  let some holder := p.holder | throw .inventory
  let some mode := w.mode | throw .qualification
  if !((mode == .originalOnly && holder == c.source.leaving) ||
       (mode == .replacement && holder == c.agreement.ref.incoming)) then throw .qualification
  if hu : 0 < units then
    if hr : 0 < rate then
      let e : ReciprocalPerformance.Exchange Party (Item × Nat) :=
        ⟨holder,c.source.counterparty,units,rate,hu,hr,Prod.mk w.item,Prod.mk p.item⟩
      let terms : ReciprocalPerformance.Terms := {
        deadline := fun _ => .agreed credit.origin.exercise.maturity,calendar := credit.origin.exercise.calendar}
      let accepted := w.credited.map (fun (stamp,n) => ReciprocalPerformance.Receipt.mk .provider stamp.day n)
      let paid := ReciprocalPerformance.Receipt.mk .customer cut.day (p.discharged-p.byIdentity)
      return ReciprocalPerformance.inKind e terms (paid :: accepted) .provider requested cut.day
  throw .qualification

end Obligations.ContractTransfer
