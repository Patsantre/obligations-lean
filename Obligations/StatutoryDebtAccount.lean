import Obligations.StatutoryDebt

namespace Obligations.StatutoryDebt
open Surety (Moment)
variable {Key Party Item Act : Type}

private def Case.statusFor [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (person : Party) (effective : Option Moment) (cut : Moment) : ClaimTransfer.Enforceability :=
  let r := c.ref
  let old := person == r.predecessor
  let plea := c.pleas.any (fun p => p.debt == r.debt && p.plaintiff == r.creditor && p.respondent == person &&
    !cut.before p.raised && (old || effective.any (fun t => !p.raised.before t)))
  let prior := if old then c.debt.exercise.pleadedOn else none
  ({c.debt.exercise with pleadedOn := if plea then some cut.day else prior}).onDay cut.day

structure Balance (Party Act : Type) where
  stage : Stage
  effective : Option Moment
  /-- Исходная сумма за вычетом зачтённых исполнений; пределы наследников
  и прекращение личной обязанности показываются отдельно. -/
  afterPayments : Nat
  /-- Совокупная сумма, за которую отвечают определённые по делу лица,
  до учёта срока исполнения и личных процессуальных возражений. -/
  recoverable : Option Nat
  claims : List (Obligation Party Act)

private def Case.seatFor [DecidableEq Key] [DecidableEq Party] (c : Case Key Party Item)
    (row : Key) (x : DebtAssumption.Receipt Key Party Item) (position : Outcome Party) : Except Issue (Option Party) := do
  let holds := fun p => position.holders.any (fun h => h.person == p)
  let cap := fun p => position.holders.any (fun h => h.person == p && h.isHeir)
  let capacity := if x.capacity == .carried then (c.carriedCapacity row).getD .carried else x.capacity
  match capacity with
  | .principal =>
    if !holds x.payer then throw .wrongPayment
    return some x.payer
  | .third who | .priorSurety _ who =>
    if x.payer == who || !holds who then throw .wrongPayment
    if cap x.payer then
      let some charged := c.estateCharge row | throw .capacity
      if charged.any (fun p => !cap p) then throw .wrongPayment
      return charged
    return none
  | .carried | .forwarded =>
    if position.stage == .personalDutyEnded then throw .wrongPayment
    if !position.holders.any (Holder.isHeir) then return none
    let some charged := c.estateCharge row | throw .capacity
    if charged.any (fun p => !cap p) then throw .wrongPayment
    return charged
  | .surety _ => throw .capacity

/-- Размер ответственности по этому долгу после расходов того же наследственного
предела. Для неограниченного должника сведения о наследстве не требуются. -/
def Holder.amount (h : Holder Party) (remaining used : Nat) : Except Issue Nat :=
  match h.liability with
  | .unlimited => .ok remaining
  | .estate none => if remaining == 0 then .ok 0 else .error .valuation
  | .estate (some limit) =>
    if used > limit then .error .capacity else .ok ((Surety.Heir.mk h.person limit used).available remaining)

/-- Для должников один журнал капитала. Индекс 0 зарезервирован для уже
зачтённого внешнего источника без расходования личного предела наследника. -/
private def Case.balanceWith [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (positionAt : Moment → Except Issue (Outcome Party)) (cut : Moment)
    (perform : Item → Nat → Act) : Except Issue (Balance Party Act) := do
  let outcome ← positionAt cut
  let r := c.ref
  let seats := (r.predecessor :: outcome.holders.map Holder.person).eraseDups.toArray
  let rows ← (ClaimTransfer.rowsThrough r.debt c.debt.time cut (c.debt.carried ++ c.journal) c.debt.includeOpening).mapError Issue.ledger
  let mut account := PluralObligation.Account.start (.solidaryDebtors (n := seats.size+1) (face := c.debt.claim.quantity))
  for row in rows do
    match row.event with
    | .interestPaid .. => continue
    | .internalPayment .. => throw .scope
    | .external x =>
      if x.recipient != r.creditor || x.item != c.debt.claim.item || x.payer == r.creditor then throw .wrongPayment
      if x.units == 0 then continue
      let thenAt ← positionAt row.time
      let who ← c.seatFor row.id x thenAt
      let seat : Fin (seats.size+1) ← match who with
        | none => pure 0
        | some p => do
          let some i := seats.indexOf? p | throw .identifySuccessor
          pure i.succ
      account := account.post seat x.units
  let remaining := account.remaining
  if outcome.holders.isEmpty then
    return ⟨outcome.stage,outcome.effective,remaining,if outcome.stage == .personalDutyEnded || remaining == 0 then some 0 else none,[]⟩
  let hasHeirs := outcome.holders.any (Holder.isHeir)
  let other ← if hasHeirs then
      (ClaimTransfer.rowsThrough r.event r.occurred cut c.otherEstatePayments true).mapError Issue.ledger
    else pure []
  if hasHeirs && !c.debt.claim.monetary then throw .valuation
  if other.any (fun e => rows.any (fun x => x.id == e.id) || !outcome.holders.any (fun h => h.person == e.event.1)) then throw .scope
  let mut duties := []
  let mut total := 0
  for h in outcome.holders do
    let some seat := seats.indexOf? h.person | throw .identifySuccessor
    let used := if h.isHeir then other.foldl (fun n e => if e.event.1 == h.person then n+e.event.2 else n)
      (account.attributed seat.succ) else 0
    let amount ← h.amount remaining used
    total := total+amount
    let status := c.statusFor h.person outcome.effective cut
    if amount > 0 && status == ClaimTransfer.Enforceability.evidenceMissing then throw .evidence
    if status == ClaimTransfer.Enforceability.enforceable then
      if let some duty := Money.paymentDuty h.person r.creditor (perform c.debt.claim.item) amount then duties := duty :: duties
  return ⟨outcome.stage,outcome.effective,remaining,some (min remaining total),duties.reverse⟩

def Case.balance [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) (perform : Item → Nat → Act) : Except Issue (Balance Party Act) :=
  c.balanceWith (fun t => c.atTime t asOf) cut perform

theorem Case.balanceBound [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (cut asOf : Moment) (perform : Item → Nat → Act)
    (b : Balance Party Act) (read : c.balance cut asOf perform = .ok b) :
    b.afterPayments ≤ c.debt.claim.quantity ∧
    ∀ n, b.recoverable = some n → n ≤ b.afterPayments := by
  unfold Case.balance Case.balanceWith at read
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at read
  repeat' first | contradiction | split at read
  all_goals
    cases read
    refine ⟨Nat.sub_le ..,?_⟩
    intro n eq
    cases eq <;> simp <;> exact Nat.min_le_left ..

theorem Case.balanceIgnoresAssents [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : Case Key Party Item) (ordinary : c.consent = .ordinary) (votes : List (Assent Key Party))
    (cut asOf : Moment) (perform : Item → Nat → Act) :
    ({c with assents := votes}).balance cut asOf perform = c.balance cut asOf perform := by
  exact congrArg (fun resolve => c.balanceWith resolve cut perform)
    (funext (fun t => c.ordinaryIgnoresAssents ordinary votes t asOf))

structure Action (Key Party Act : Type) where
  contract : Key
  debt : Key
  duty : Obligation Party Act
  completed : Option Moment := none

/-- Требование о конкретном действии по тому же обязательству. Денежная
оценка при ограниченной ответственности наследника требует отдельного расчёта. -/
def Case.action [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (a : Action Key Party Act) (cut asOf : Moment) : Except Issue (List (Obligation Party Act)) := do
  let p ← c.atTime cut asOf
  let r := c.ref
  if a.contract != r.contract || a.debt != r.debt || a.duty.debtor != r.predecessor || a.duty.creditor != r.creditor then throw .scope
  if c.debt.claim.monetary || c.debt.claim.quantity != 1 then throw .scope
  if a.completed.any (fun endAt => !cut.before endAt) || p.stage == .personalDutyEnded then return []
  if p.holders.isEmpty then throw .identifySuccessor
  if p.holders.any (Holder.isHeir) then throw .valuation
  if (← c.balance cut asOf (fun _ _ => ())).afterPayments == 0 then return []
  let mut result := []
  for h in p.holders do
    let status := c.statusFor h.person p.effective cut
    if status == .evidenceMissing then throw .evidence
    if status == .enforceable then result := {a.duty with debtor := h.person} :: result
  return result.reverse

end Obligations.StatutoryDebt
