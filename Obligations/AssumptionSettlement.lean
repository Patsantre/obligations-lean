import Obligations.AssumedPerformance

namespace Obligations.DebtAssumption
open Surety (Moment)
variable {Key Party Item Act : Type}

/-- Изменение состава должников сохраняет содержание отдельной обязанности,
включая воздержание и исполнение в натуре. Для взыскания учитываются также
срок, уже состоявшееся исполнение и порядок субсидиарной ответственности. -/
def Agreement.duties [DecidableEq Party] (a : Agreement Key Party) (d : Decision) (o : Obligation Party Act) :
    Except Problem (Option (Obligation Party Act) × Option (Obligation Party Act)) := do
  if o.debtor != a.ref.original || o.creditor != a.ref.creditor then throw .wrongDebt
  return (if d.mode.owesOriginal then some o else none,
          if d.mode.owesIncoming then some {o with debtor := a.ref.incoming} else none)

structure InternalBalance (Item : Type) where
  transferred : Nat := 0
  reimbursed : Nat := 0
  compensationItem : Option Item := none
  compensationBase : Nat := 0
  compensationPaid : Nat := 0
  withoutStatutoryTransfer : Nat := 0
  deriving DecidableEq

def InternalBalance.remaining (s : InternalBalance Item) := s.transferred-s.reimbursed

private def InternalBalance.accrue [DecidableEq Key] [DecidableEq Party] (s : InternalBalance Item)
    (r : Ref Key Party) (terms : Option (InternalTerms Key Party Item)) (p : Contribution) (asOf : Moment) :
    Except Problem (InternalBalance Item) := do
  if let some t := terms then
    if t.ref != r then throw .scope
    if !p.time.before t.effective then
      if t.provedOn.before t.effective || asOf.before t.provedOn then throw .evidence
      match t.rule with
      | .excludedByAgreement | .excludedByNature => return {s with withoutStatutoryTransfer := s.withoutStatutoryTransfer+p.units}
      | .compensate item _ den =>
        if den == 0 then throw .internalAccount
        return {s with compensationItem := some item,compensationBase := s.compensationBase+p.units}
  match p.mode with
  | .solidary | .subsidiary => return {s with transferred := s.transferred+p.units}
  | .replacement => return {s with withoutStatutoryTransfer := s.withoutStatutoryTransfer+p.units}
  | .originalOnly => throw .internalAccount

def InternalBalance.compensation (s : InternalBalance Item) (terms : Option (InternalTerms Key Party Item)) : Except Problem Nat := do
  if s.compensationBase == 0 then return 0
  let some t := terms | throw .internalAccount
  let .compensate _ num den := t.rule | throw .internalAccount
  let product := s.compensationBase*num
  if den == 0 || product%den != 0 then throw .internalAccount
  return product/den-s.compensationPaid

def File.internalAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut asOf : Moment) : Except Problem (InternalBalance Item) := do
  let (external,_) ← f.atTime cut asOf
  let r := f.agreement.ref
  if !external.unclassified.isEmpty then throw .evidence
  let credits := external.incomingPayments.map (fun p => (p.time,p))
  let mut s : InternalBalance Item := {}
  for row in ← f.rows cut do
    match row.event with
    | .external _ =>
      if let some p := credits.lookup row.time then s ← s.accrue r f.internalTerms p asOf
    | .interestPaid .. => pure ()
    | .internalPayment head payer recipient item units =>
      if payer != r.original || recipient != r.incoming then throw .wrongReceipt
      match head with
      | .subrogation =>
        if item != f.debt.claim.item || units > s.remaining then throw .internalAccount
        s := {s with reimbursed := s.reimbursed+units}
      | .compensation =>
        if s.compensationItem != some item || units > (← s.compensation f.internalTerms) then throw .internalAccount
        s := {s with compensationPaid := s.compensationPaid+units}
  return s

structure Inside (Key Party Item Act : Type) where
  balance : InternalBalance Item
  /-- Остаток перешедшего основного требования с прежним идентификатором и предметом. -/
  title : Option (ClaimTransfer.Claim Key Party Item)
  subrogation : Option (Obligation Party Act)
  compensation : Option (Obligation Party Act)

def File.inside [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (cut asOf : Moment) (perform : Item → Nat → Act) (dueOnly := false) : Except Problem (Inside Key Party Item Act) := do
  let s ← f.internalAt cut asOf
  let r := f.agreement.ref
  let title := if s.remaining == 0 then none else some {f.debt.claim with creditor := r.incoming,quantity := s.remaining}
  let required := fun (terms : ClaimTransfer.ExerciseTerms) => do
    let status := terms.onDay cut.day
    if status == .evidenceMissing then throw Problem.evidence
    pure (status == .enforceable)
  let statutory ← if dueOnly && s.remaining > 0 then required f.debt.exercise else pure true
  let amount ← s.compensation f.internalTerms
  let compensable ← if dueOnly && amount > 0 then do
    let some terms := f.internalTerms.bind InternalTerms.due | throw .evidence
    required terms
    else pure true
  let sub := if statutory then title.bind (fun c => c.duty r.incoming s.remaining perform) else none
  let paid := if compensable then s.compensationItem.bind
    (fun item => Money.paymentDuty r.original r.incoming (perform item) amount) else none
  return ⟨s,title,sub,paid⟩

/-- При квалификации документа как поручительства возможное денежное
требование выводится по гл. 3 из просрочки, формы, объёма и срока поручительства. -/
def File.suretyPrincipal [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (terms : Surety.Terms Key Party) (cut asOf : Moment) (demand : Surety.DemandFacts := {})
    (hearing : Option (Surety.Hearing Key Party) := none) : Except Problem (Option (Obligation Party Nat)) := do
  let (s,d) ← f.atTime cut asOf
  if d.finding != .surety then return none
  let r := f.agreement.ref
  if terms.id != r.agreement || terms.creditor != r.creditor || terms.surety != r.incoming || terms.debtor != r.original then throw .scope
  if !f.debt.claim.monetary then throw (.surety .valuationRequired)
  if terms.totalPaymentLimit.isSome && !s.unclassified.isEmpty then throw .evidence
  let .specified key := terms.scope | throw .scope
  if key != r.debt || hearing.any (fun h => h.secured != key) || s.suretyPayments.any (fun p => p.under != some terms.id) then throw .scope
  let some agreed := d.agreed | throw .evidence
  if terms.effectiveFrom < agreed.day then throw .chronology
  let now := f.debt.exercise.onDay cut.day
  let previous := f.debt.exercise.onDay (cut.day-1)
  if s.account.remaining > 0 && (now == .evidenceMissing || previous == .evidenceMissing) then throw .evidence
  let overdue := if cut.day > 0 && now == .enforceable && previous == .enforceable then s.account.remaining else 0
  let debt : Surety.Debt Key Party := ⟨r.debt,r.original,r.creditor,overdue,{},demand⟩
  (terms.claim cut.day [debt] s.suretyPayments none hearing).mapError Problem.surety

end Obligations.DebtAssumption
