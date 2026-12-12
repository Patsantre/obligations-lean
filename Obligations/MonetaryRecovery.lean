import Obligations.InterestTerms

/-! Сарбаш, гл. 5, § 4. Расчёт по одному денежному нарушению. Договорная
неустойка, выбор способа защиты и зачёт убытков относятся к этому эпизоду. -/
namespace Obligations.Damages.DefaultInterest
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act : Type}

inductive Sanction where | penalty | interest deriving DecidableEq
inductive Mode where | penaltyOnly | together | choice deriving DecidableEq

structure Arrangement (Key Party : Type) where
  ref : Ref Key Party
  basis : Specific Key
  mode : Mode
  applies : Evidence

structure PenaltyTerms (Key Party : Type) where
  statute : Option Penalty.Statutory := none
  clause : Option (Penalty.Clause Key) := none
  review : Option PenaltyRecovery.Review := none
  lossRule : Option (PenaltyRecovery.Terms Key Party) := none
  lossChoices : Option (PenaltyRecovery.Choices Key Party) := none
  relation : Option (Arrangement Key Party) := none
  choices : Option (PenaltyRecovery.Choices Key Party Sanction) := none

/-- other описывает две суммы по ст. 394: неустойку и убытки, в том числе
возможные варианты до отдельного выбора между ними. -/
structure Branch (α : Type) where
  interest : α
  other : PenaltyRecovery.Rights α
  deriving DecidableEq

inductive Recovery (α : Type) where
  | settled (claim : Branch α)
  | choose (ifPenalty ifInterest : Branch α)
  deriving DecidableEq

def Branch.map (b : Branch α) (g : α → β) : Branch β := ⟨g b.interest,b.other.map g⟩
def Recovery.map (r : Recovery α) (g : α → β) : Recovery β :=
  match r with
  | .settled b => .settled (b.map g)
  | .choose p i => .choose (p.map g) (i.map g)

abbrev Balance (Key : Type) := Except (Issue Key) Nat

private def PenaltyTerms.mode [DecidableEq Key] [DecidableEq Party] (terms : PenaltyTerms Key Party)
    (ref : Ref Key Party) (origin : Penalty.Origin) (asOf : Moment) : Except (Issue Key) Mode := do
  if let some term := terms.relation then
    if term.ref != ref then throw .scope
    let some applies := term.applies.atTime asOf | throw .penaltyTerms
    if applies then return term.mode
  if origin != .contract then
    if let some rule := terms.lossRule then
      if rule.ref != ref then throw .scope
      let some applies := rule.applies.atTime asOf | throw .penaltyTerms
      if applies && rule.kind != .offset then throw .penaltyTerms
  return .penaltyOnly

private def paidFor [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (credit : Credit Key)
    (cut asOf : Moment) : Except (Issue Key) Nat := do
  let rows ← (f.entries cut asOf (· == credit)).mapError Issue.damages
  return sumCredits rows credit

private def checkUnpaid [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (credit : Credit Key)
    (cut asOf : Moment) : Except (Issue Key) Unit := do
  if (← paidFor f credit cut asOf) > 0 then throw (.damages .incompatibleCredit)

/-- От первой просрочки до первого дня с погашенной просроченной суммой.
Для санкции последующая просрочка по новому взносу является другим эпизодом. -/
private def Account.principalThrough (a : Account Key Party) (cut : Moment) : Nat := Id.run do
  let mut last := a.ref.occurred.day
  for day in [a.ref.occurred.day:cut.day+1] do
    if (a.incident.breachOn day).getD 0 == 0 then break
    last := day
  return last

private def Account.branch [DecidableEq Key] [DecidableEq Party] (a : Account Key Party)
    (f : File Key Party) (pricing : Pricing Key Party) (terms : PenaltyTerms Key Party)
    (fine : PenaltyRecovery.Accrual Key Party) (b : Breach Key Party)
    (withPenalty withInterest : Bool) (cut asOf : Moment) : Except (Issue Key) (Branch (Balance Key)) := do
  let sanction := if withPenalty then fine else {fine with law := none,clause := none,review := none}
  let lossChoices := terms.lossChoices.getD ⟨f.completeThrough,[]⟩
  let settle := fun file periodFine atCut cover =>
    PenaltyRecovery.assessWithInterest file (some b) periodFine (if withPenalty then terms.lossRule else none)
      lossChoices atCut asOf cover withInterest
  let atOpening : MaturedBalance Key Party := fun past opening due => do
    let prior := {sanction with throughDay := min sanction.throughDay (opening.day-1)}
    let (unpaid,_) ← (settle past prior opening (.ok due)).mapError Issue.damages
    unpaid.mapError Issue.damages
  let interest : Balance Key := if withInterest then (a.price f pricing cut asOf (some atOpening)).map Priced.awarded else .ok 0
  let cover := interest.mapError (fun _ => Damages.Issue.interestEvidence)
  let (unpaid,rights) ← (settle f sanction cut cover).mapError Issue.damages
  let detailed := fun e => match e with
    | Damages.Issue.interestEvidence => match interest with
      | .error why => why | .ok _ => Issue.damages e
    | _ => Issue.damages e
  return ⟨unpaid.mapError detailed,rights.map (fun r => r.mapError detailed)⟩

/-- Расчёт исхода при условии о выборе меры. Проверки оплаты и расчёт
сумм выполняются только для требуемых ветвей, в порядке проверки дела. -/
def resolveElection (chosen : Option Sanction) (interestUnpaid penaltyUnpaid : Unit → Except (Issue Key) Unit)
    (hasAward : Bool) (branch : Sanction → Except (Issue Key) (Branch (Balance Key))) :
    Except (Issue Key) (Recovery (Balance Key)) := do
  if chosen != some .interest then interestUnpaid ()
  if chosen != some .penalty then
    penaltyUnpaid ()
    if hasAward then throw .penaltyTerms
  match chosen with
  | some s => return .settled (← branch s)
  | none => return .choose (← branch .penalty) (← branch .interest)

/-- Расчёт по документам до чтения журнала выбора меры. -/
inductive RecoveryBasis (Key : Type) where
  | fixed (amounts : Branch (Balance Key))
  | alternatives (amounts : Sanction → Except (Issue Key) (Branch (Balance Key)))

def Account.recoveryBasis [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (terms : PenaltyTerms Key Party) (pricing : Pricing Key Party) (cut asOf : Moment) :
    Except (Issue Key) (RecoveryBasis Key) := do
  if f.ref != a.ref || f.market.currency != a.currency then throw .scope
  if asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw .incomplete
  let empty : Branch (Balance Key) := ⟨.ok 0,.payable (.ok 0) (.ok 0)⟩
  if !(← a.hasDelay cut asOf) then return .fixed empty
  let last := a.principalThrough cut
  let liable ← a.responsible last asOf
  if !liable then return .fixed empty
  let fine : PenaltyRecovery.Accrual Key Party :=
    {ref := a.ref,currency := a.currency,incident := a.incident,law := terms.statute,clause := terms.clause,
     throughDay := last,rounding := a.rounding,review := terms.review,
     adjustBase := a.baseDuringDelay.map fun _ day known opening =>
       (a.eligibleBase false day known opening).mapError fun
         | .damages why => why
         | .scope => .scope
         | _ => .penaltyEvidence}
  let branch := a.branch f pricing terms fine ⟨a.ref,.liable⟩
  let some selected ← (fine.selected f).mapError Issue.damages | do
    if f.penalty.isSome then throw .penaltyTerms
    checkUnpaid f .paidPenalty cut asOf
    return .fixed (← branch false true cut asOf)
  match ← terms.mode a.ref selected.origin asOf with
  | .penaltyOnly =>
    checkUnpaid f .paidInterest395 cut asOf
    return .fixed (← branch true false cut asOf)
  | .together => return .fixed (← branch true true cut asOf)
  | .choice =>
    return .alternatives (fun | .penalty => branch true false cut asOf | .interest => branch false true cut asOf)

/-- Все условия в одной выписке охватывают одну непрерывную просрочку.
При одновременном взыскании проценты имеют зачётный характер по отношению
к потерям, а отношение самой неустойки к убыткам определяет ст. 394. -/
def Account.recovery [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (terms : PenaltyTerms Key Party) (pricing : Pricing Key Party) (cut asOf : Moment) :
    Except (Issue Key) (Recovery (Balance Key)) := do
  match ← a.recoveryBasis f {terms with choices := none} pricing cut asOf with
  | .fixed b => return .settled b
  | .alternatives branch =>
    let choices := terms.choices.getD ⟨f.completeThrough,[]⟩
    let chosen ← (choices.atTime a.ref cut asOf).mapError Issue.damages
    resolveElection chosen (fun _ => checkUnpaid f .paidInterest395 cut asOf)
      (fun _ => checkUnpaid f .paidPenalty cut asOf) f.penalty.isSome
      branch

def Account.recoveryDuties [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (terms : PenaltyTerms Key Party) (pricing : Pricing Key Party) (cut asOf : Moment) (pay : Key → Nat → Act) :=
  (a.recovery f terms pricing cut asOf).map fun result =>
    result.map (fun balance => balance.map (Money.paymentDuty a.ref.debtor a.ref.creditor (pay a.currency)))

end Obligations.Damages.DefaultInterest
