import Obligations.LiabilityLimits
import Obligations.PenaltyJudgment

/-! Сарбаш, гл. 5, § 13, с. 292–295. Один судебный вывод о размере
ответственности по указанной статье потерь, совокупности убытков или неустойке. -/
namespace Obligations.Damages.CreditorConduct
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party : Type}

inductive Reason where
  /-- Причинный вклад обеих сторон в само нарушение. Ответственность
  должника (по вине или на началах риска) проверяется в деле отдельно. -/
  | sharedBreach (culpableCreditor debtorContributed creditorContributed : Evidence)
  | increasedLoss (culpableCreditor causalIncrease : Evidence)
  | couldMitigate (reasonableMeasureAvailable omitted wouldReduceLoss : Evidence)
  | increasedPenalty (culpableCreditor causalIncrease : Evidence)
  | badFaithAffectingPenalty (established : Evidence)
  deriving DecidableEq

private def conjunction (facts : List Evidence) (known : Moment) : Option Bool :=
  let xs := facts.map (·.atTime known)
  if xs.contains (some false) then some false else if xs.contains none then none else some true

def Reason.established (r : Reason) (known : Moment) : Option Bool :=
  match r with
  | .sharedBreach a b c | .couldMitigate a b c => conjunction [a,b,c] known
  | .increasedLoss a b | .increasedPenalty a b => conjunction [a,b] known
  | .badFaithAffectingPenalty e => e.atTime known

inductive Target (Key : Type) where | head (id : Key) | allDamages | penalty
  deriving DecidableEq

inductive Power where | mustReduce | mayReduce | noGround | pending deriving DecidableEq

structure Order where
  /-- Суд оценил эту конкретную базу и определил оставшуюся сумму. -/
  base : Nat
  remaining : Nat
  known : Moment
  deriving DecidableEq

structure Review (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  currency : Key
  target : Target Key
  /-- Граница охваченных последствий, например последний день начисления пени. -/
  throughTime : Moment
  /-- После этой даты недоказанное возражение должника не служит основанием снижения. -/
  evidenceClosed : Option Moment
  reasons : List Reason
  order : Option Order := none
  deriving DecidableEq

def Review.power (r : Review Key Party) (asOf : Moment) : Power := Id.run do
  let closed := r.evidenceClosed.filter (fun t => !asOf.before t)
  let known := closed.getD asOf
  let proved := fun reason => Reason.established reason known == some true
  let penalty := r.target matches .penalty
  let reasons := r.reasons.filter fun x => match x with
    | .sharedBreach .. => true
    | .increasedPenalty .. | .badFaithAffectingPenalty .. => penalty
    | _ => !penalty
  let mandatory := fun reason => !penalty && (reason matches Reason.sharedBreach _ _ _)
  if reasons.any (fun x => mandatory x && proved x) then return .mustReduce
  let unresolved := fun x => closed.isNone && (Reason.established x known).isNone
  if reasons.any (fun x => mandatory x && unresolved x) then return .pending
  if reasons.any proved then return .mayReduce
  if reasons.any unresolved then return .pending
  return .noGround

private def Review.retained [DecidableEq Key] [DecidableEq Party] (r : Review Key Party)
    (ref : Ref Key Party) (currency : Key) (cut asOf : Moment) (net previouslyExcluded : Nat) :
    Except (Issue Key) Nat := do
  if r.ref != ref || r.currency != currency then throw .scope
  if asOf.before cut || r.throughTime.before ref.occurred ||
      r.evidenceClosed.any (·.before r.throughTime) || r.order.any (fun o =>
        o.known.before r.throughTime || r.evidenceClosed.any (o.known.before ·)) then throw .chronology
  if cut.before r.throughTime then return net
  let gross := net+previouslyExcluded
  if gross == 0 then return net
  let power := r.power asOf
  if power == .pending then throw (.factNeeded r.id)
  let order := r.order.filter (fun o => !asOf.before o.known)
  if power == .noGround then
    if order.any (fun o => o.base != gross || o.remaining != gross) then throw (.conflictingEntry r.id)
    return net
  let some o := order | throw (.factNeeded r.id)
  if o.base != gross || net < o.remaining || (power == .mustReduce && o.remaining == gross) then
    throw (.conflictingEntry r.id)
  return o.remaining

/-- Дополнительный вычет по одной и той же базе. В неё входят суммы,
уже исключённые при специальном расчёте (например, по замещающей сделке).
Их нельзя вычесть повторно. Последующий платёж в счёт убытков учитывается отдельно. -/
def Review.deduction [DecidableEq Key] [DecidableEq Party] (r : Review Key Party)
    (ref : Ref Key Party) (currency : Key) (cut asOf : Moment) (net previouslyExcluded : Nat) :
    Except (Issue Key) Nat :=
  (r.retained ref currency cut asOf net previouslyExcluded).map (net - ·)

/-- Одна консолидированная оценка данного предмета. Те же документы могут
поступить повторно. Два разных решения требуют согласования. -/
def select [DecidableEq Key] [DecidableEq Party] (reviews : List (Review Key Party))
    (ref : Ref Key Party) (target : Target Key) (cut : Moment) : Except (Issue Key) (Option (Review Key Party)) := do
  let xs := reviews.filter (fun r => r.target == target && !cut.before r.throughTime)
  if xs.any (fun r => r.ref != ref) then throw .scope
  let some first := xs.head? | return none
  let latest := xs.foldl (fun a b => if a.throughTime.before b.throughTime then b else a) first
  if xs.any (fun x => x.throughTime == latest.throughTime && x != latest) then throw (.conflictingEntry latest.id)
  return some latest

theorem deductionBounded [DecidableEq Key] [DecidableEq Party] (r : Review Key Party)
    (ref : Ref Key Party) (currency : Key) (cut asOf : Moment) (net prior actual : Nat)
    (result : r.deduction ref currency cut asOf net prior = .ok actual) : actual ≤ net := by
  cases h : r.retained ref currency cut asOf net prior with
  | error e => simp [Review.deduction,h,Except.map] at result
  | ok left =>
    simp [Review.deduction,h,Except.map] at result
    omega

/-- Расчёт по датированному решению на уже частично уменьшенной базе. -/
theorem orderedDeduction [DecidableEq Key] [DecidableEq Party] (r : Review Key Party)
    (cut known : Moment) (o : Order) (net prior : Nat)
    (dated : known.before cut = false) (start : r.throughTime.before r.ref.occurred = false)
    (closed : r.evidenceClosed.any (·.before r.throughTime) = false)
    (afterScope : o.known.before r.throughTime = false)
    (afterClose : r.evidenceClosed.any (o.known.before ·) = false)
    (inScope : cut.before r.throughTime = false) (visible : known.before o.known = false)
    (order : r.order = some o) (base : o.base = net + prior) (positive : net + prior ≠ 0)
    (bound : o.remaining ≤ net)
    (power : r.power known = .mayReduce ∨ (r.power known = .mustReduce ∧ o.remaining ≠ net + prior)) :
    r.deduction r.ref r.currency cut known net prior = .ok (net - o.remaining) := by
  obtain may | ⟨must,strict⟩ := power <;>
    simp_all [Review.deduction,Review.retained,Option.any,Option.filter,Except.map,
      bind,Except.bind,pure,Except.pure,Nat.not_lt_of_ge]

end Obligations.Damages.CreditorConduct
