import Obligations.SubsidiaryClaim

/-! Статья 399, п. 3 и 4. Предупреждение до каждой выплаты, участие
в деле и возражения по первоначальному долгу. -/
namespace Obligations.Subsidiary
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

structure SecondaryCall (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  byParty : Party
  toParty : Party
  served : Moment
  known : Moment
  amount : Nat
  /-- Установлено, что перечисления по этому требованию совершены в счёт
  ответственности по указанному основанию. -/
  paidUnderBasis : Evidence
  deriving DecidableEq

structure Warning (Key Party : Type) where
  ref : Ref Key Party
  call : Key
  sender : Party
  recipient : Party
  delivered : Moment
  informedOfClaim : Evidence

structure Suit (Key Party : Type) where
  ref : Ref Key Party
  call : Key
  plaintiff : Party
  defendant : Party
  filed : Moment
  /-- Если рассмотрение уже завершено, участие должно было состояться
  до этой процессуальной границы. -/
  judgment : Option Moment := none
  /-- Фактическое привлечение основного должника с извещением по делу. -/
  joined : Option (Party × Moment × Evidence) := none

structure Objection (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  byParty : Party
  against : Party
  arose : Moment
  invoked : Moment
  validAgainstCreditor : Evidence
  /-- Затронутая часть цены в тех же единицах, что и зачисленные выплаты. -/
  pricePart : Portion

structure ReturnPayment (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  debtor : Party
  recipient : Party
  when : Moment
  known : Moment
  amount : Nat
  deriving DecidableEq

structure InternalFile (Key Party : Type) where
  completeThrough : Moment
  calls : List (SecondaryCall Key Party)
  warnings : List (Warning Key Party) := []
  suits : List (Suit Key Party) := []
  objections : List (Objection Key Party) := []
  returned : List (ReturnPayment Key Party) := []

inductive InternalBasis (Key Party : Type) where
  | regress (source : Basis Key) (applies : Evidence)
  | surety (terms : Surety.Terms Key Party)

inductive InternalKind where | regress | transferred deriving DecidableEq

structure InternalPosition where
  kind : InternalKind
  paid : Nat
  openToObjections : Nat
  establishedDefences : Nat
  returned : Nat
  due : Nat
  deriving DecidableEq

private def InternalFile.protectedPayment [DecidableEq Key] [DecidableEq Party] (f : InternalFile Key Party)
    (call : SecondaryCall Key Party) (paid asOf : Moment) : Except (Issue Key) Bool := do
  let r := call.ref
  let mut warned := false
  let mut noticeUnknown := false
  for w in f.warnings do
    if w.ref != r || w.call != call.id || w.sender != r.additional || w.recipient != r.principal ||
        w.delivered.before call.served || !w.delivered.before paid then continue
    match w.informedOfClaim.atTime asOf with
    | some true => warned := true
    | some false => pure ()
    | none => noticeUnknown := true
  let mut joinderUnknown := false
  for s in f.suits do
    if s.ref != r || s.call != call.id || s.plaintiff != r.creditor || s.defendant != r.additional ||
        paid.before s.filed then continue
    if s.judgment.any (·.before s.filed) then throw .chronology
    let some (party,date,proved) := s.joined | return false
    if date.before s.filed then throw .chronology
    if party != r.principal || !date.before paid || s.judgment.any (fun j => !date.before j) then return false
    match proved.atTime asOf with
    | some false => return false
    | some true => warned := true
    | none => joinderUnknown := true
  if joinderUnknown || (!warned && noticeUnknown) then throw (.proof call.id)
  return warned

def Case.internal [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (f : InternalFile Key Party)
    (basis : InternalBasis Key Party) (cut asOf : Moment) (otherDebts : List (Surety.Receipt Key) := []) :
    Except (Issue Key) InternalPosition := do
  let l := c.ledger
  let r := l.ref
  let xs ← l.rows cut asOf
  if c.basis.id != r.basis || otherDebts.any (·.debt == r.debt) then throw .scope
  if f.completeThrough.before cut then throw .incomplete
  let calls ← unique SecondaryCall.id (f.calls.filter (fun q => q.ref == r && !cut.before q.served))
  let kind ← match basis with
    | .regress source applies => do
      let id := source.id
      if !(← established applies asOf id) then throw .recourseBasis
      pure InternalKind.regress
    | .surety terms => do
      terms.check |>.mapError Issue.surety
      if terms.id != r.basis || terms.surety != r.additional || terms.route == .solidary ||
          !terms.selects r.debt r.principal r.creditor then throw .scope
      pure InternalKind.transferred
  let mut paid := 0
  let mut exposed := 0
  let mut deduction := 0
  for p in xs do
    if p.ref != r || p.amount == 0 then continue
    let .additional callId := p.kind | continue
    if p.posted.before c.effective || !(← established c.applies asOf r.basis) then throw .recourseBasis
    if let .surety terms := basis then
      if p.posted.day < terms.effectiveFrom || !terms.activeOn p.posted.day || !terms.covers .principal then throw .scope
    let some call := calls.find? (·.id == callId) | throw .scope
    if call.byParty != r.creditor || call.toParty != r.additional then throw .scope
    if p.posted.before call.served || call.known.before call.served then throw .chronology
    if asOf.before call.known then throw (.proof call.id)
    if !(← established call.paidUnderBasis asOf call.id) then throw .recourseBasis
    let sum := xs.foldl (fun n x => if x.ref == r && x.kind == .additional callId then n+x.amount else n) 0
    if sum > call.amount then throw .allocation
    if xs.any (fun x => x.id != p.id && x.posted == p.posted && x.amount > 0) ||
        l.debt.payments.any (fun x => x.amount > 0 && (⟨x.day,24⟩ : Moment) == p.posted) then throw .allocation
    let before := l.outstanding (xs.filter (·.id != p.id)) p.posted
    if before.hi-before.lo < p.amount then throw .allocation
    let part : Portion := ⟨before.lo,before.lo+p.amount⟩
    paid := paid+p.amount
    let liableToDefences ← match kind with
      | .transferred => pure true
      | .regress => (f.protectedPayment call p.posted asOf).map (!·)
    if liableToDefences then
      exposed := exposed+p.amount
      let mut portions := []
      for o in f.objections do
        if o.ref != r || o.byParty != r.principal || o.against != r.additional ||
            p.posted.before o.arose || cut.before o.invoked then continue
        if o.invoked.before o.arose || o.pricePart.hi < o.pricePart.lo then throw .chronology
        if o.pricePart.hi ≤ part.lo || part.hi ≤ o.pricePart.lo then continue
        if ← established o.validAgainstCreditor asOf o.id then portions := o.pricePart :: portions
      deduction := deduction+part.covered portions
  let returns ← unique ReturnPayment.id (f.returned.filter (fun x => x.ref == r && !cut.before x.when))
  for x in returns do
    if x.debtor != r.principal || x.recipient != r.additional then throw .scope
    if x.known.before x.when then throw .chronology
    if asOf.before x.known then throw (.proof x.id)
    let returnedBy : Nat := returns.foldl (fun n y => if !x.when.before y.when then n+y.amount else n) 0
    let paidBy : Nat := xs.foldl (fun n y => if y.ref == r && (y.kind matches .additional _) &&
      !x.when.before y.posted then n+y.amount else n) 0
    if returnedBy > paidBy then throw .allocation
  let reimbursed := returns.foldl (fun n x => n+x.amount) 0
  if reimbursed > paid then throw .allocation
  let mut balance := paid - reimbursed
  if let .surety terms := basis then
    if (terms.remainingLimit cut.day otherDebts).any (· < paid) then throw .allocation
    let (debt,journal) := l.snapshot xs cut
    let recovery : Surety.RecoveryFile Key Party := {
      terms,loan := debt,journal,returnedToSurety := returns.map (fun x => ⟨x.when.day,x.amount⟩)}
    -- Переходит первоначальное требование в фактически уплаченной части.
    balance := recovery.unreimbursed cut.day
  return ⟨kind,paid,exposed,deduction,reimbursed,balance-deduction⟩

def Case.internalDuty [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (f : InternalFile Key Party)
    (basis : InternalBasis Key Party) (cut asOf : Moment) (pay : Key → Nat → Act)
    (otherDebts : List (Surety.Receipt Key) := []) :=
  let r := c.ledger.ref
  (c.internal f basis cut asOf otherDebts).map fun p => Money.paymentDuty r.principal r.additional (pay r.currency) p.due

end Obligations.Subsidiary
