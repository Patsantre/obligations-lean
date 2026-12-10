import Obligations.Damages

/-! Сарбаш, гл. 5, § 16, с. 302–309. Одна оговорка и одно наступление
согласованного риска. Договорные пределы относятся к этому событию.
Размеры выражены в младших единицах одной валюты. -/
namespace Obligations.Indemnity
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Damages (Ref Market Amount)
variable {Key Party Act : Type}

inductive Issue (Key : Type) where
  | scope | chronology | incomplete | agreement | occurrence | loss (id : Key)
  | conflict (id : Key) | valuation (why : Damages.Issue Key) | rounding
  | intent | ruling | allocation | transfer (why : ClaimTransfer.Statutory.Problem)
  deriving DecidableEq

private def all (xs : List (Option Bool)) : Option Bool :=
  if some false ∈ xs then some false else if none ∈ xs then none else some true

inductive ContractKind where | other | corporate | shares | participationInterest
  deriving DecidableEq

inductive Price where
  | fixed (amount : Nat)
  | measured (shareBps : Nat := 10000) (cap : Option Nat := none)
      (rounding : CurrencyClause.Rounding := .exact)
  deriving DecidableEq

structure Agreement (Key Party : Type) where
  contract : Key
  id : Key
  debtor : Party
  creditor : Party
  agreed : Moment
  /-- Начало покрытия, если стороны специально предусмотрели иной период. -/
  coversFrom : Option Moment := none
  kind : ContractKind
  /-- Обе стороны действовали в бизнесе при заключении соглашения. -/
  bothInBusiness : Evidence
  individualParty : Evidence
  explicitIndemnity : Evidence
  clauseConcluded : Evidence
  clauseValid : Evidence
  /-- Пункт 3. Влияние каждого возможного порока основного договора. -/
  survivesInvalidity : Bool := true
  survivesNonConclusion : Bool := true
  risk : Key
  target : Party
  /-- Вид потери и тот, у кого она возникла непосредственно. -/
  protectedLosses : List (Key × Party)
  currency : Key
  price : Option Price

structure Event (Key Party : Type) where
  ref : Ref Key Party
  risk : Key
  target : Party
  occurred : Evidence
  relatedToContract : Evidence
  independentOfBreach : Evidence
  /-- Недобросовестное содействие самого получателя наступлению события. -/
  procuredInBadFaith : Evidence

inductive Timing where
  | incurred (onDate : Moment)
  | future (outlayOn inevitableFrom : Moment)
  deriving DecidableEq

def Timing.starts : Timing → Moment
  | .incurred t | .future _ t => t

structure Loss (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  kind : Key
  bearer : Party
  timing : Timing
  /-- Имущественная потеря доказана для
  управомоченного лица, включая опосредованный интерес при покупке долей. -/
  harmsBeneficiary : Evidence
  causedByEvent : Evidence
  /-- Для будущего расхода — доказанность его неизбежности с указанной даты. -/
  established : Evidence
  value : Amount Key
  deriving DecidableEq

inductive CashKind (Key : Type) where
  /-- Восстановление данной потери из независимого источника. -/
  | restoration (loss : Key)
  /-- Часть действительного возмещения, отнесённая на каждое требование
  к причинителю. none означает, что распределение ещё не установлено. -/
  | indemnity (forRights : Option (List (Key × Nat)))
  deriving DecidableEq

structure Cash (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  currency : Key
  paid : Moment
  known : Moment
  payer : Party
  recipient : Party
  amount : Nat
  kind : CashKind Key
  deriving DecidableEq

structure Ruling (Key Party : Type) where
  ref : Ref Key Party
  known : Moment
  assessed : Nat
  remaining : Nat

structure Review (Key Party : Type) where
  /-- Установлены умысел получателя и причинный вклад в увеличение суммы. -/
  intentionalIncrease : Evidence
  closed : Option Moment := none
  judgment : Option (Ruling Key Party) := none

structure Case (Key Party : Type) where
  clause : Agreement Key Party
  event : Event Key Party
  baseInvalid : Evidence := .pending
  baseNotConcluded : Evidence := .pending
  market : Market Key
  losses : List (Loss Key Party)
  cash : List (Cash Key Party) := []
  review : Option (Review Key Party) := none
  completeThrough : Moment

private def Agreement.eligible (a : Agreement Key Party) (asOf : Moment) : Option Bool :=
  let business := a.bothInBusiness.atTime asOf
  if a.kind == .other then business else
  let citizen := a.individualParty.atTime asOf
  if business == some true || citizen == some true then some true
  else if business.isNone || citizen.isNone then none else some false

def Case.covered [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) :
    Except (Issue Key) Bool := do
  let a := c.clause
  let e := c.event
  let r := e.ref
  if asOf.before cut then throw .chronology
  if c.completeThrough.before cut then throw .incomplete
  if r.contract != a.contract || r.duty != a.id || r.debtor != a.debtor || r.creditor != a.creditor ||
      a.currency != c.market.currency || a.debtor == a.creditor then throw .scope
  if cut.before r.occurred || cut.before a.agreed || r.occurred.before (a.coversFrom.getD a.agreed) ||
      e.risk != a.risk || e.target != a.target || a.price.isNone then
    return false
  let terms := all [a.eligible asOf,a.explicitIndemnity.atTime asOf,a.clauseConcluded.atTime asOf,a.clauseValid.atTime asOf,
    if a.survivesInvalidity then some true else (c.baseInvalid.atTime asOf).map (!·),
    if a.survivesNonConclusion then some true else (c.baseNotConcluded.atTime asOf).map (!·)]
  let trigger := all [e.occurred.atTime asOf,e.relatedToContract.atTime asOf,e.independentOfBreach.atTime asOf,
    (e.procuredInBadFaith.atTime asOf).map (!·)]
  if terms == some false || trigger == some false then return false
  if terms.isNone then throw .agreement
  if trigger.isNone then throw .occurrence
  return true

theorem autonomousClause [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (invalid notConcluded : Evidence) (cut asOf : Moment)
    (hi : c.clause.survivesInvalidity = true) (hn : c.clause.survivesNonConclusion = true) :
    ({c with baseInvalid := invalid,baseNotConcluded := notConcluded}).covered cut asOf = c.covered cut asOf := by
  simp [Case.covered,hi,hn]

/-- Движения отобраны по эпизоду, валюте и дате зачисления. Для проверки
противоречий учитывается также иная запись под тем же идентификатором. -/
def Case.entries [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment)
    (includeKind : CashKind Key → Bool) : Except (Issue Key) (List (Cash Key Party)) := do
  if asOf.before cut then throw .chronology
  if c.completeThrough.before cut then throw .incomplete
  let r := c.event.ref
  let visible := c.cash.filter (fun p => p.ref == r && !cut.before p.paid)
  let mut kept := []
  for p in visible.eraseDups do
    if !includeKind p.kind then continue
    if visible.any (fun q => q.id == p.id && q != p) then throw (.conflict p.id)
    if p.known.before p.paid then throw .chronology
    if asOf.before p.known then throw (.loss p.id)
    if p.currency != c.clause.currency then throw .scope
    if p.kind matches .indemnity _ then
      if p.paid.before r.occurred then throw .chronology
      if p.payer != r.debtor || p.recipient != r.creditor then throw .scope
    kept := p :: kept
  return kept

private def Price.fromLoss (p : Price) (base : Nat) : Except (Issue Key) Nat := do
  match p with
  | .fixed amount => return amount
  | .measured bps cap rounding =>
    let numerator := base*bps
    if let some top := cap then
      if top*10000 ≤ numerator then return top
    let n : CurrencyClause.Nominal := .reduced numerator 10000 (by decide)
    (n.quote .one rounding).mapError (fun _ => Issue.rounding)

private def Case.lossValue [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (l : Loss Key Party) (p : Price) (cut asOf : Moment) : Except (Issue Key) Nat := do
  if !c.clause.protectedLosses.contains (l.kind,l.bearer) || cut.before l.timing.starts then return 0
  if l.timing.starts.before c.event.ref.occurred then throw .chronology
  if let .future outlay since := l.timing then
    if outlay.before since then throw .chronology
  let some yes := all [l.harmsBeneficiary.atTime asOf,l.causedByEvent.atTime asOf,l.established.atTime asOf]
    | throw (.loss l.id)
  if !yes then return 0
  -- Для твёрдой суммы достаточно доказанного факта положительных потерь.
  if p matches .fixed _ then return 1
  let gross ← (l.value.value c.market l.id asOf).mapError Issue.valuation
  let rows ← c.entries cut asOf (· == .restoration l.id)
  let mut restored := 0
  for x in rows do
    if x.recipient != l.bearer && x.recipient != c.clause.creditor then throw .scope
    if x.paid.before l.timing.starts then throw .chronology
    restored := restored+x.amount
  return gross-restored

def Case.contractAmount [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  if !(← c.covered cut asOf) then return 0
  let some price := c.clause.price | return 0
  let rows := c.losses.filter (fun l => l.ref == c.event.ref && !cut.before l.timing.starts)
  let mut total := 0
  let mut missing := none
  for l in rows.eraseDups do
    if rows.any (fun q => q.id == l.id && q != l) then throw (.conflict l.id)
    match c.lossValue l price cut asOf with
    | .ok n => total := total+n
    | .error e@(.loss _) | .error e@(.valuation (.estimateRequired _)) | .error e@(.valuation (.factNeeded _))
    | .error e@(.valuation .priceDate) | .error e@(.valuation (.marketEvidence _)) => missing := some e
    | .error e => throw e
  match price with
  | .fixed n => if total > 0 || n == 0 then return n
  | .measured bps cap _ =>
    if bps == 0 then return 0
    if let some top := cap then
      if top*10000 ≤ total*bps then return top
  if let some issue := missing then throw issue
  if total == 0 then return 0
  price.fromLoss total

private def Review.apply [DecidableEq Key] [DecidableEq Party] (v : Review Key Party) (r : Ref Key Party)
    (n : Nat) (asOf : Moment) : Except (Issue Key) Nat := do
  let closed := v.closed.filter (fun t => !asOf.before t)
  if closed.any (fun t => t.before r.occurred) then throw .chronology
  let intentional := v.intentionalIncrease.atTime (closed.getD asOf)
  let ruling := v.judgment.filter (fun j => !asOf.before j.known)
  if let some j := ruling then
    if j.known.before r.occurred || closed.any (fun t => j.known.before t) then throw .chronology
    if j.ref != r || j.assessed != n || j.remaining > n then throw .ruling
    if j.remaining == n then return n
    if v.intentionalIncrease.atTime (closed.getD j.known) != some true then throw .ruling
    return j.remaining
  if intentional == some false || (intentional.isNone && closed.isSome) then return n
  if intentional.isNone then throw .intent
  throw .ruling

def Case.awarded [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  let n ← c.contractAmount cut asOf
  if n == 0 then return 0
  if let some v := c.review then return ← v.apply c.event.ref n asOf
  return n

def Case.balance [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  let n ← c.awarded cut asOf
  if n == 0 then return 0
  let rs ← c.entries cut asOf (fun k => k matches .indemnity _)
  return n - rs.foldl (fun paid x => paid+x.amount) 0

def Case.duty [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (cut asOf : Moment)
    (pay : Key → Nat → Act) := do
  let n ← c.balance cut asOf
  return Money.paymentDuty c.clause.debtor c.clause.creditor (pay c.clause.currency) n

end Obligations.Indemnity
