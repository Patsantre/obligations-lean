import Obligations.CoverDamages

/-! Сарбаш, гл. 5, § 6, с. 275–276. Статья 397. Поручение третьему лицу
или исполнение своими силами. Один однородный объём работы в одном деле. -/
namespace Obligations.Damages.AtDebtorExpense
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Item Act : Type}

inductive Title where | ownership | economicManagement | operationalManagement deriving DecidableEq
inductive Subject where
  | makeAndTransfer (under : Title) | giveUse | work | service | other
  deriving DecidableEq
inductive Source where | statute | otherLegalAct | contract | natureOfDuty deriving DecidableEq

structure Rules where
  subject : Subject
  thirdPartyBar : Option (Source × Evidence) := none
  ownBar : Option (Source × Evidence) := none

def Rules.allows (rules : Rules) (own : Bool) (asOf : Moment) : Option Bool :=
  if rules.subject == .other then some false else
    match (if own then rules.ownBar else rules.thirdPartyBar) with
    | none => some true
    | some (_,bar) => (bar.atTime asOf).map (!·)

inductive Price where
  | reasonable (established : Evidence)
  /-- Установленная разумная часть расходов на оплату именно этого исполнителя. -/
  | admitted (maximum : Nat) (known : Moment)
  deriving DecidableEq

inductive Route (Party : Type) where
  | own | thirdParty (who : Party) (price : Price)
  deriving DecidableEq

inductive End where | obtained | abandoned deriving DecidableEq

structure Saving (Key : Type) where
  id : Key
  /-- Установленное уменьшение первоначальной встречной цены за тот же объём. -/
  effective : Moment
  known : Moment
  amount : Nat
  deriving DecidableEq

structure Job (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  orderedBy : Party
  route : Route Party
  item : Key
  units : Nat
  ordered : Moment
  known : Moment
  timely : Evidence
  /-- Получение результата либо прекращение попытки, с датой подтверждения. -/
  ended : Option (End × Moment × Moment) := none
  savedPrice : Option (Saving Key) := none
  deriving DecidableEq

inductive CostKind where | providerFee | ownResources | incidental deriving DecidableEq

structure Cost (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  job : Key
  payer : Party
  currency : Key
  kind : CostKind
  amount : Nat
  when : Moment
  known : Moment
  /-- false для сметы, true для фактически понесённого расхода. -/
  incurred : Bool
  /-- Необходимость и причинная связь этой статьи с заменяющим исполнением. -/
  necessary : Evidence
  deriving DecidableEq

structure Book (Key Party : Type) where
  rules : Rules
  completeThrough : Moment
  jobs : List (Job Key Party) := []
  costs : List (Cost Key Party) := []

structure Volume where
  obtained : Nat := 0
  inProgress : Nat := 0
  deriving DecidableEq

private def volume (jobs : List (Job Key Party)) (atTime : Moment) : Volume := Id.run do
  let mut v : Volume := {}
  for j in jobs do
    if atTime.before j.ordered then continue
    if let some (kind,ended,_) := j.ended then
      if !atTime.before ended then
        if kind == .obtained then v := {v with obtained := v.obtained+j.units}
        continue
    v := {v with inProgress := v.inProgress+j.units}
  return v

structure Position where
  originalRemaining : Nat
  replacement : Volume
  necessaryCosts : Nat := 0
  saved : Nat := 0
  firstCost : Option Moment := none
  deriving DecidableEq

def Position.available (p : Position) := p.originalRemaining - (p.replacement.obtained+p.replacement.inProgress)
def Position.additionalCost (p : Position) := p.necessaryCosts-p.saved

theorem noExpenseBeyondNecessary (p : Position) : p.additionalCost ≤ p.necessaryCosts := Nat.sub_le ..

private def insertUnique [DecidableEq Key] [DecidableEq α] (key : α → Key) (xs : List α) (x : α) :
    Except (Issue Key) (List α) := do
  let some prev := xs.find? (fun y => key y == key x) | return x :: xs
  if prev != x then throw (.conflictingEntry (key x))
  return xs

private def Price.allow (p : Price) (id : Key) (fee : Nat) (asOf : Moment) : Except (Issue Key) Nat := do
  if fee == 0 then return 0
  match p with
  | .reasonable e =>
    -- При спорной или чрезмерной цене требуется оценить её разумную часть.
    if e.atTime asOf == some true then return fee
    throw (.marketEvidence id)
  | .admitted cap known => if asOf.before known then throw (.marketEvidence id) else return min cap fee

private def Book.jobsAt [DecidableEq Key] [DecidableEq Party] (book : Book Key Party)
    (r : Ref Key Party) (lot : Cover.Lot Key) (cut asOf : Moment) :
    Except (Issue Key) (List (Job Key Party)) := do
  if asOf.before cut then throw .chronology
  if book.completeThrough.before cut then throw .incomplete
  let mut jobs := []
  for j in book.jobs do
    if j.ref != r || cut.before j.ordered then continue
    if j.ordered.before r.occurred || j.known.before j.ordered then throw .chronology
    if asOf.before j.known then throw (.factNeeded j.id)
    if j.orderedBy != r.creditor || j.item != lot.item || j.units == 0 then throw .scope
    if let .thirdParty who _ := j.route then
      if who == r.creditor || who == r.debtor then throw .scope
    if let some (_,ended,known) := j.ended then
      if ended.before j.ordered || known.before ended then throw .chronology
      if !cut.before ended && asOf.before known then throw (.factNeeded j.id)
    jobs ← insertUnique Job.id jobs j
  return jobs

private def Book.costsAt [DecidableEq Key] [DecidableEq Party] (book : Book Key Party)
    (r : Ref Key Party) (lot : Cover.Lot Key) (jobs : List (Job Key Party)) (cut asOf : Moment) :
    Except (Issue Key) (List (Cost Key Party)) := do
  let mut costs := []
  for c in book.costs do
    if c.ref != r || cut.before c.when then continue
    let some j := jobs.find? (·.id == c.job) | throw .scope
    if c.when.before j.ordered || c.known.before c.when then throw .chronology
    if asOf.before c.known then throw (.factNeeded c.id)
    if c.currency != lot.currency || c.payer != r.creditor then throw .scope
    if (j.route matches .own) && c.kind == .providerFee then throw .scope
    costs ← insertUnique Cost.id costs c
  return costs

private def capacity (jobs : List (Job Key Party)) (lot : Cover.Lot Key)
    (remainingAt : Moment → Except (SourceIssue Key) Nat) (cut : Moment) :
    Except (SourceIssue Key) Position := do
  let now := volume jobs cut
  let result : Position := ⟨lot.units,now,0,0,none⟩
  if now.obtained+now.inProgress > lot.units then throw .history
  for j in jobs do
    let thenVolume := volume jobs j.ordered
    if thenVolume.obtained+thenVolume.inProgress > (← remainingAt j.ordered) then throw .history
  return result

structure Proposal (Key Party : Type) where
  ref : Ref Key Party
  byParty : Party
  item : Key
  units : Nat
  route : Route Party
  fee : Nat := 0
  timely : Evidence

/-- Допустимость конкретного нового поручения на дату среза. Будущие расходы
ещё не включены в денежное требование. -/
def Book.mayArrange [DecidableEq Key] [DecidableEq Party] (book : Book Key Party) (b : Breach Key Party)
    (lot : Cover.Lot Key) (remainingAt : Moment → Except (SourceIssue Key) Nat)
    (q : Proposal Key Party) (cut asOf : Moment) : Except (SourceIssue Key) Bool := do
  if asOf.before cut then throw (.damages .chronology)
  if lot.side != .buy || q.ref != b.ref || q.item != lot.item then throw .identity
  if cut.before b.ref.occurred || q.byParty != b.ref.creditor || q.units == 0 then return false
  if let .thirdParty who _ := q.route then
    if who == q.byParty || who == b.ref.debtor then return false
  let jobs ← (book.jobsAt b.ref lot cut asOf).mapError SourceIssue.damages
  let p ← capacity jobs lot remainingAt cut
  if q.units > p.available then return false
  let timely := q.timely.atTime asOf
  let allowed := book.rules.allows (q.route matches .own) asOf
  if allowed == some false || timely == some false then return false
  if allowed.isNone || timely.isNone then throw (.damages (.factNeeded b.ref.episode))
  match q.route with
  | .own => return true
  | .thirdParty _ (.reasonable e) =>
    let some ok := e.atTime asOf | throw (.damages (.marketEvidence q.item))
    return ok
  | .thirdParty _ (.admitted maximum known) =>
    if asOf.before known then throw (.damages (.marketEvidence q.item))
    return q.fee ≤ maximum

/-- remainingAt возвращает объём, ещё не исполненный первоначальным должником.
Принятые от замещающего исполнителя единицы считаются в отдельном журнале. -/
def Book.position [DecidableEq Key] [DecidableEq Party] (book : Book Key Party) (b : Breach Key Party)
    (lot : Cover.Lot Key) (remainingAt : Moment → Except (SourceIssue Key) Nat) (cut asOf : Moment) :
    Except (SourceIssue Key) Position := do
  if lot.side != .buy then throw .identity
  let jobs ← (book.jobsAt b.ref lot cut asOf).mapError SourceIssue.damages
  let costs ← (book.costsAt b.ref lot jobs cut asOf).mapError SourceIssue.damages
  let result ← capacity jobs lot remainingAt cut
  let mut out := result
  let mut savings : List (Saving Key) := []
  for j in jobs do
    let relevant := costs.filter (fun c => c.job == j.id && c.incurred && c.amount > 0)
    -- Экономия встречной цены остаётся фактом даже при отказе во взыскании
    -- отдельной позиции затрат на ту же замену.
    if let some s := j.savedPrice then
      if !cut.before s.effective then
        if s.effective.before j.ordered || s.known.before s.effective then throw (.damages .chronology)
        if asOf.before s.known then throw (.damages (.factNeeded j.id))
        if s.amount > j.units*lot.price then throw .identity
        savings ← (insertUnique Saving.id savings s).mapError SourceIssue.damages
    if relevant.isEmpty || b.liability == .excused then continue
    let allowed := book.rules.allows (j.route matches .own) asOf
    let timely := j.timely.atTime asOf
    if allowed == some false || timely == some false then continue
    if allowed.isNone || timely.isNone then throw (.damages (.factNeeded j.id))
    if b.liability == .unknown then throw (.damages .liabilityEvidence)
    let mut fee := 0
    let mut extra := 0
    let mut feeFrom := none
    for c in relevant do
      let some needed := c.necessary.atTime asOf | throw (.damages (.factNeeded c.id))
      if !needed then continue
      if c.kind == .providerFee then
        fee := fee+c.amount
        if feeFrom.all (fun prev => c.when.before prev) then feeFrom := some c.when
      else
        extra := extra+c.amount
        if out.firstCost.all (fun prev => c.when.before prev) then out := {out with firstCost := some c.when}
    if let .thirdParty _ price := j.route then fee ← (price.allow j.id fee asOf).mapError SourceIssue.damages
    if fee > 0 then
      if let some day := feeFrom then
        if out.firstCost.all (fun prev => day.before prev) then out := {out with firstCost := some day}
    out := {out with necessaryCosts := out.necessaryCosts+fee+extra}
  let saved := savings.foldl (fun n s => n+s.amount) 0
  if saved > lot.units*lot.price then throw .identity
  return {out with saved}

/-- Одно уже выданное поручение стороннему исполнителю по согласованному
разумному пределу цены. Сметная и понесённая затраты различаются флагом incurred. -/
structure Replacement (Key Party : Type) where
  breach : Breach Key Party
  lot : Cover.Lot Key
  provider : Party
  id : Key
  receipt : Key
  ordered : Moment
  units : Nat
  fee : Nat
  ceiling : Nat
  saving : Nat
  incurred : Bool

def Replacement.book (x : Replacement Key Party) : Book Key Party :=
  let r := x.breach.ref
  let t := x.ordered
  let fact := Evidence.decided true t
  let j : Job Key Party := ⟨r,x.id,r.creditor,.thirdParty x.provider (.admitted x.ceiling t),
    x.lot.item,x.units,t,t,fact,none,some ⟨x.id,t,t,x.saving⟩⟩
  let c : Cost Key Party := ⟨r,x.receipt,x.id,r.creditor,x.lot.currency,.providerFee,x.fee,t,t,x.incurred,fact⟩
  ⟨⟨.work,none,none⟩,t,[j],[c]⟩

def Replacement.supported (x : Replacement Key Party) : Prop :=
  x.lot.side = .buy ∧ x.ordered.before x.breach.ref.occurred = false ∧
  x.provider ≠ x.breach.ref.creditor ∧ x.provider ≠ x.breach.ref.debtor ∧
  0 < x.units ∧ x.units ≤ x.lot.units ∧ x.saving ≤ x.units*x.lot.price ∧ x.breach.liability = .liable

def Replacement.feeDue (x : Replacement Key Party) := if x.incurred then min x.ceiling x.fee else 0

theorem Replacement.position [DecidableEq Key] [DecidableEq Party] (x : Replacement Key Party)
    (known : Moment) (clock : known.before x.ordered = false) (valid : x.supported) :
    x.book.position x.breach x.lot (fun _ => .ok x.lot.units) x.ordered known =
      .ok ⟨x.lot.units,⟨0,x.units⟩,x.feeDue,x.saving,if x.feeDue > 0 then some x.ordered else none⟩ := by
  obtain ⟨buy,chron,pc,pd,positive,units,saving,liable⟩ := valid
  have self : x.ordered.before x.ordered = false := by simp [Moment.before]
  have overall := Nat.le_trans saving (Nat.mul_le_mul_right x.lot.price units)
  have feePos : 0 < x.fee ↔ x.fee ≠ 0 := by omega
  cases incurred : x.incurred <;> by_cases free : x.fee = 0 <;>
    simp [Book.position,book,Book.jobsAt,Book.costsAt,insertUnique,capacity,volume,Id.run,Price.allow,
      Rules.allows,Evidence.atTime,feeDue,buy,chron,clock,self,pc,pd,Nat.ne_of_gt positive,liable,
      Nat.not_lt.mpr units,Nat.not_lt.mpr saving,Nat.not_lt.mpr overall,incurred,feePos,free,List.find?,List.filter,
      List.isEmpty,List.forIn,List.forIn.loop,Option.all,Except.mapError,pure,Except.pure,bind,Except.bind]

  by_cases admitted : 0 < min x.ceiling x.fee <;> simp [admitted,Nat.not_lt.mpr overall]

def Replacement.proposal (x : Replacement Key Party) (n : Nat) : Proposal Key Party :=
  ⟨x.breach.ref,x.breach.ref.creditor,x.lot.item,n,.own,0,.decided true x.ordered⟩

theorem Replacement.canArrange [DecidableEq Key] [DecidableEq Party] (x : Replacement Key Party)
    (known : Moment) (clock : known.before x.ordered = false) (valid : x.supported) (n : Nat) :
    x.book.mayArrange x.breach x.lot (fun _ => .ok x.lot.units) (x.proposal n) x.ordered known =
      .ok (decide (0 < n ∧ n + x.units ≤ x.lot.units)) := by
  obtain ⟨buy,chron,pc,pd,positive,units,_,_⟩ := valid
  have self : x.ordered.before x.ordered = false := by simp [Moment.before]
  simp [Book.mayArrange,book,proposal,Book.jobsAt,insertUnique,capacity,volume,Id.run,Rules.allows,
    Evidence.atTime,buy,chron,clock,self,pc,pd,Nat.ne_of_gt positive,Nat.not_lt.mpr units,
    Position.available,List.forIn,List.forIn.loop,Except.mapError,pure,Except.pure,bind,Except.bind]

  by_cases zero : n = 0
  · simp [zero]
  · have positiveN := Nat.pos_of_ne_zero zero
    by_cases fits : n + x.units ≤ x.lot.units
    · have h : ¬ x.lot.units - x.units < n := by omega
      simp [zero,positiveN,fits,h]
    · have h : x.lot.units - x.units < n := by omega
      simp [zero,positiveN,fits,h]

/-- Одна статья расходов на замену и отдельные доказанные последствия того же
нарушения. Проводки о возмещении читаются из обычного дела об убытках. -/
def award [DecidableEq Key] [DecidableEq Party] (p : Position) (b : Breach Key Party) (f : File Key Party)
    (head : Key) (cut asOf : Moment) (pay : Key → Nat → Act)
    (actualAtReview : Option (Moment × Nat) := none) : Except (Issue Key) (Award Party Act) := do
  if b.ref != f.ref || f.heads.any (·.id == head) then throw .scope
  let some first := p.firstCost | return ← f.award (some b) cut asOf pay
  let amount : Amount Key := match actualAtReview with
    | none => .established p.additionalCost asOf
    | some (stamp, covered) => .reviewedExpense p.additionalCost asOf stamp covered
  let h : Head Key := ⟨head,first,.decided true asOf,.actual amount⟩
  {f with heads := h :: f.heads}.award (some b) cut asOf pay

def workClaim [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (f : File Key Party) (terms : Cover.WorkPrice Key)
    (head : Key) (catalog : Item → Key) (book : Book Key Party) (cut asOf : Moment)
    (responsibility : Ref Key Party → Penalty.Liability) (pay : Key → Nat → Act) :
    Except (SourceIssue Key) (Position × Award Party Act) := do
  if f.ref.contract != c.source.contract || terms.work != f.ref.duty then throw .identity
  if asOf.before cut then throw (.damages .chronology)
  if book.completeThrough.before cut || f.completeThrough.before cut then throw (.damages .incomplete)
  let event ← workDelay c f.ref.duty f.ref.episode cut asOf responsibility
  let some b := event | do
    let s ← (c.statement cut asOf).mapError SourceIssue.contract
    let some w := s.duties.find? (·.id == f.ref.duty) | throw .identity
    if book.jobs.any (fun j => j.ref == f.ref && !cut.before j.ordered) then throw .history
    return (⟨w.remaining,{},0,0,none⟩,← (f.award none cut asOf pay).mapError SourceIssue.damages)
  if b.ref != f.ref then throw .identity
  let snapshot := fun stamp => Cover.workLotAt c b stamp terms f.market.place catalog asOf
  let lot ← Cover.workLotAt c b cut terms f.market.place catalog asOf false
  if lot.currency != f.market.currency then throw .identity
  if book.costs.any (fun row => row.ref == b.ref && row.incurred && !cut.before row.when &&
      f.heads.any (·.id == row.id)) then throw (.damages .scope)
  let p ← book.position b lot (fun stamp => (snapshot stamp).map Cover.Lot.units) cut asOf
  let review ← (CreditorConduct.select f.creditorConduct f.ref (.head head) cut).mapError SourceIssue.damages
  let mut covered := none
  if let some r := review then
    if r.throughTime.before cut && !r.throughTime.before b.ref.occurred then
      let earlierLot ← Cover.workLotAt c b r.throughTime terms f.market.place catalog asOf false
      let earlier ← book.position b earlierLot (fun stamp => (snapshot stamp).map Cover.Lot.units) r.throughTime asOf
      covered := some (r.throughTime, earlier.additionalCost)
  return (p,← (award p b f head cut asOf pay covered).mapError SourceIssue.damages)

def workMayArrange [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (c : ContractTransfer.Case Key Party Item) (terms : Cover.WorkPrice Key) (site : Key)
    (catalog : Item → Key) (book : Book Key Party) (q : Proposal Key Party) (cut asOf : Moment) :
    Except (SourceIssue Key) Bool := do
  if q.ref.contract != c.source.contract || terms.work != q.ref.duty then throw .identity
  if asOf.before cut then throw (.damages .chronology)
  let some b ← workDelay c q.ref.duty q.ref.episode cut asOf (fun _ => .unknown) | return false
  if b.ref != q.ref then throw .identity
  let snapshot := fun stamp => Cover.workLotAt c b stamp terms site catalog asOf
  let lot ← snapshot cut
  book.mayArrange b lot (fun stamp => (snapshot stamp).map Cover.Lot.units) q cut asOf

end Obligations.Damages.AtDebtorExpense
