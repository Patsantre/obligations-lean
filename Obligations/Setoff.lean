import Obligations.Discharge

/-! Сарбаш, гл. 6, §§ 4–5, с. 316–320. Односторонний зачёт по ст. 410–411.
Заявление указывает два требования, общую единицу и предел. Юридический
момент погашения и момент, с которого заявление можно учитывать, различны. -/
namespace Obligations.Setoff
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
open Discharge
open Damages (Issue)
variable {Party : Type}

private def yes := Evidence.decided true ⟨0,0⟩
private def no := Evidence.decided false ⟨0,0⟩
private def later (a b : Moment) := if a.before b then b else a
private def earlier (a b : Moment) := if a.before b then a else b

inductive Subject where
  | money (currencyAndUnit : String)
  | goods (kind grade unit : String)
  deriving DecidableEq

inductive Protected where | ordinary | lifeOrHealth | lifetimeMaintenance | alimony deriving DecidableEq

inductive Term where
  /-- Даты наступления срока и количества единиц. -/
  | dated (amounts : List Delay.Entry)
  | installments (openedOn : Nat) (amounts : List Delay.Entry)
  /-- Для пассивного требования указывается установленная дата допустимости
  обычного исполнения, если она уже известна. -/
  | noDeadline (ordinaryFrom : Option Moment)
  | onDemand (ordinaryFrom : Option Moment)
  deriving DecidableEq

structure Claim (Party : Type) where
  target : Target String Party
  subject : Subject
  term : Term
  extent : Extent := .whole
  protection : Protected := .ordinary
  /-- Вывод о давности для данного заявления, включая применимые
  перерывы или приостановления. Используется по активному требованию. -/
  limitationExpired : Evidence := no
  deriving DecidableEq

def Claim.ofInstallments (contract unit : String) (debt : Security.Installments String Party) : Claim Party :=
  {target := ⟨contract,debt.id,debt.debtor,debt.creditor⟩,subject := .money unit,
   term := .installments debt.openedOn (debt.schedule.map fun x => ⟨⟨x.day,0⟩,x.amount⟩)}

inductive Prohibition where
  | statute (basis : String) (applies : Evidence)
  | contract (clause : String) (applies : Evidence)
  deriving DecidableEq

structure Notice (Party : Type) where
  id : String
  active : Claim Party
  passive : Claim Party
  declarant : Party
  recipient : Party
  delivery : UnilateralExercise.Delivery
  orderInDay : Nat := 0
  limit : Option Nat := none
  /-- С какого момента требования принадлежат указанным лицам и однородны.
  Дата возникновения каждого требования проверяется также по книге. -/
  compatibleFrom : Option Moment := none
  /-- Установленное законное исключение для незрелого активного требования. -/
  activeEarlyByLaw : Option (String × Moment) := none
  /-- Допустимое досрочное исполнение пассивного требования в данном деле. -/
  passiveEarly : Option (String × Moment) := none
  validDeclaration : Evidence := yes
  deliveryProved : Evidence := yes
  prohibitions : List Prohibition := []
  deriving DecidableEq

def Notice.delivered (n : Notice Party) : Option Moment := n.delivery.day.map (fun day => ⟨day,n.orderInDay⟩)

/-- Оценка условий конкретного заявления. Момент зрелости частей долга
проверяется далее по собственным графикам двух требований. -/
private def Notice.permittedFor [DecidableEq Party] (n : Notice Party) (holder : Party) (asOf : Moment) : Option Bool :=
  let parties := n.declarant == n.active.target.creditor && n.active.target.debtor == n.passive.target.creditor &&
    n.declarant == n.passive.target.debtor && n.recipient == holder && n.declarant != n.recipient
  let clear := n.prohibitions.map fun ban => match ban with
    | .statute _ e | .contract _ e => (e.atTime asOf).map (!·)
  Delay.together ([some parties,some (n.active.subject == n.passive.subject),
    some (n.active.protection == .ordinary && n.passive.protection == .ordinary),
    (n.active.limitationExpired.atTime asOf).map (!·),n.deliveryProved.atTime asOf,n.validDeclaration.atTime asOf] ++ clear)

def Notice.permitted [DecidableEq Party] (n : Notice Party) (asOf : Moment) : Option Bool :=
  n.permittedFor n.passive.target.creditor asOf

theorem passiveLimitationIrrelevant [DecidableEq Party] (n : Notice Party) (e : Evidence) (asOf : Moment) :
    {n with passive := {n.passive with limitationExpired := e}}.permitted asOf = n.permitted asOf := rfl

theorem activeLimitationBars [DecidableEq Party] (n : Notice Party) (asOf : Moment)
    (barred : n.active.limitationExpired.atTime asOf = some true) : n.permitted asOf = some false := by
  simp [Notice.permitted,Notice.permittedFor,barred,Delay.together]

private def insertBy (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: insertBy before x ys

private def sameCalendar (left right : List Delay.Entry) :=
  let atTime := fun (rows : List Delay.Entry) (when : Moment) =>
    rows.foldl (fun n e => if e.when == when then n+e.amount else n) 0
  (left ++ right).all (fun e => atTime left e.when == atTime right e.when)

private def calendar (claim : Claim Party) (d : Duty String Party) (isActive : Bool) (early : Option Moment) :
    Except (Issue String) (List Delay.Entry) := do
  let s := d.case.schedule
  let adjust := fun (day : Moment) => later s.opens (early.elim day (earlier day))
  if let .installments opened parts := claim.term then
    let expected := parts.map fun e => Delay.Entry.mk ⟨e.when.day+1,0⟩ e.amount
    if s.opens != ⟨opened,0⟩ || (s.due != expected && !sameCalendar s.due expected) then throw .scope
  match claim.term with
  | .dated parts | .installments _ parts =>
    if parts.foldl (fun v e => v+e.amount) 0 != s.units then throw .scope
    return parts.map (fun e => ⟨adjust e.when,e.amount⟩)
  | .noDeadline day | .onDemand day =>
    if isActive then return [⟨s.opens,s.units⟩]
    if let some due := day then return [⟨adjust due,s.units⟩]
    return early.toList.map (fun m => ⟨later s.opens m,s.units⟩)

/-- Сроки активного требования с учётом установленного специального основания. -/
def Notice.activeCalendar (n : Notice Party) (d : Duty String Party) :=
  calendar n.active d true (n.activeEarlyByLaw.map Prod.snd)

private structure Stage (Party : Type) where
  notice : Notice Party
  permitted : Option Bool
  effective : Moment
  decision : Moment
  active : Portion
  passive : Portion

private def eligiblePart (extent : Portion) (rows : List Delay.Entry) (when : Moment) : Portion :=
  let n := rows.foldl (fun v e => if when.before e.when then v else v+e.amount) 0
  ⟨extent.lo,max extent.lo (min extent.hi n)⟩

private def Notice.stages [DecidableEq Party] (n : Notice Party) (b : Book String Party) (asOf : Moment)
    (holder : Party := n.passive.target.creditor) : Except (Issue String) (List (Stage Party)) := do
  let some delivered := n.delivered | return []
  let permitted := n.permittedFor holder asOf
  if asOf.before delivered || n.limit == some 0 || permitted == some false then return []
  let a ← b.findDuty n.active.target
  let p ← b.findDuty n.passive.target
  let opened := later a.case.schedule.opens p.case.schedule.opens
  let start := later opened (n.compatibleFrom.getD opened)
  if delivered.before start then return []
  let activeScope ← a.range n.active.extent
  let passiveScope ← p.range n.passive.extent
  let aa ← n.activeCalendar a
  let pp ← calendar n.passive p false (n.passiveEarly.map Prod.snd)
  let dates := ((aa ++ pp).map (fun x => later start x.when)).eraseDups
  let mut out := []
  for atTime in dates.foldr (insertBy Moment.before) [] do
    if asOf.before atTime then continue
    let x := eligiblePart activeScope aa atTime
    let y := eligiblePart passiveScope pp atTime
    if x.lo < x.hi && y.lo < y.hi && !out.any (fun (s : Stage Party) => s.active == x && s.passive == y) then
      out := ⟨n,permitted,atTime,later atTime delivered,x,y⟩ :: out
  return out

/-- Обе записи одной операцией прекращают равное количество однородных
единиц. На каждой стороне указана позиция первой погашаемой единицы. -/
structure Match where
  declaration : String
  effective : Moment
  decision : Moment
  activeStart : Nat
  passiveStart : Nat
  units : Nat
  passiveRef : String × String
  deriving DecidableEq

def Match.activePart (x : Match) : Portion := ⟨x.activeStart,x.activeStart+x.units⟩
def Match.passivePart (x : Match) : Portion := ⟨x.passiveStart,x.passiveStart+x.units⟩

theorem equalExtinction (x : Match) :
    x.activePart.hi-x.activePart.lo = x.units ∧ x.passivePart.hi-x.passivePart.lo = x.units := by
  simp only [Match.activePart,Match.passivePart]
  omega

structure Result (Party : Type) where
  asOf : Moment
  book : Book String Party
  entries : List Match := []

def Result.applied (r : Result Party) (id : String) : Nat :=
  (r.entries.filter (·.declaration == id)).foldl (fun n x => n+x.units) 0

def Result.remaining [DecidableEq Party] (r : Result Party) (k : Target String Party) (atTime : Moment)
    (extent := Extent.whole) := r.book.remaining k atTime r.asOf extent

/-- Один денежный долг: участки номинала расположены в применимой очереди
ст. 319. Исходные размеры составляющих установлены на начало истории;
проценты за просрочку идут вслед за тремя очередями ст. 319. -/
def Result.components [DecidableEq Party] (r : Result Party) (target : Target String Party)
    (opening : PaymentComponents.Debt) (when : Moment) (priority := PaymentComponents.statutory) :
    Except (Issue String) PaymentComponents.Debt := do
  let d ← r.book.findDuty target
  if d.case.schedule.units != opening.total then throw .scope
  let c ← r.book.history target when r.asOf
  let mut start := 0
  let mut balances := opening
  for component in [priority.first,priority.second,priority.third] do
    let stop := start+opening.amount component
    let part ← c.position ⟨start,stop⟩ when r.asOf
    balances := balances.setAmount component part.outstanding
    start := stop
  let last ← c.position ⟨start,opening.total⟩ when r.asOf
  return {balances with delayInterest := last.outstanding}

private def lengthOf (xs : List Portion) := xs.foldl (fun n p => n+(p.hi-p.lo)) 0

private def nextChunk (xs : List Portion) (p : Portion) (amount : Nat) : List Portion :=
  if p.lo+amount < p.hi then ⟨p.lo+amount,p.hi⟩ :: xs else xs

private def firstUnits (xs : List Portion) (limit : Nat) : List Portion := Id.run do
  let mut parts := []
  let mut left := limit
  for x in xs do
    if left == 0 then break
    let n := min left (x.hi-x.lo)
    parts := ⟨x.lo,x.lo+n⟩ :: parts
    left := left-n
  return parts.reverse

/-- Какой объём был бы доступен, если в один и тот же момент первым
оказался зачёт. Отдельно сохраняем наступление срока и возникновение долга. -/
private def withoutConcurrent [DecidableEq Party] (c : Delay.Case String Party) (b : Book String Party)
    (posted : List Match) (when : Moment) : Option (Delay.Case String Party) := Id.run do
  let fromHere := fun (e : Delay.EndOfPerformance String Party) => b.records.any (fun row =>
    row.target == Target.ofRef e.ref && row.id == e.id && posted.any (fun m =>
      m.decision == when && row.ground == .setoff m.declaration))
  let payments := c.schedule.paid.filter (fun p => p.when != when || p.amount == 0)
  let ends := c.ends.filter (fun e => e.ref != c.schedule.ref || e.when != when || fromHere e)
  if payments.length == c.schedule.paid.length && ends.length == c.ends.length then return none
  return some {c with schedule := {c.schedule with paid := payments},ends}

/-- Складываем только части, сохранявшиеся при действии заявления. Поэтому
более ранние платежи сохраняются даже при обратном действии зачёта. -/
private def Stage.post [DecidableEq Party] (s : Stage Party) (r : Result Party) (asOf : Moment) :
    Except (Issue String) (Result Party) := do
  let n := s.notice
  let used := r.applied n.id
  if n.limit.any (· ≤ used) then return r
  let a ← r.book.history n.active.target s.decision asOf
  let p ← r.book.history n.passive.target s.decision asOf
  let mut xs ← a.openParts s.active s.decision asOf
  let mut ys ← p.openParts s.passive s.decision asOf
  let size := fun (aa pp : List Portion) =>
    let room := min (lengthOf aa) (lengthOf pp)
    min room (n.limit.elim room (· - used))
  let activeBefore := lengthOf xs
  let passiveBefore := lengthOf ys
  let intended := size xs ys
  let mut left := intended
  let ca := withoutConcurrent a r.book r.entries s.decision
  let cp := withoutConcurrent p r.book r.entries s.decision
  if ca.isSome || cp.isSome then
    let beforeA ← ca.elim (pure xs) (fun c => c.openParts s.active s.decision asOf)
    let beforeP ← cp.elim (pure ys) (fun c => c.openParts s.passive s.decision asOf)
    let possible := size beforeA beforeP
    if possible != left || firstUnits xs left != firstUnits beforeA possible ||
        firstUnits ys left != firstUnits beforeP possible then throw .chronology
  if left == 0 then return r
  if s.permitted.isNone then throw (.factNeeded n.id)
  let mut out := r
  for _ in [:xs.length+ys.length] do
    if left == 0 then break
    let x :: xt := xs | throw .scope
    let y :: yt := ys | throw .scope
    let amount := min left (min (x.hi-x.lo) (y.hi-y.lo))
    let m : Match := ⟨n.id,s.effective,s.decision,x.lo,y.lo,amount,(n.passive.target.contract,n.passive.target.duty)⟩
    let id := "зачёт/" ++ toString n.id.length ++ "/" ++ n.id ++ "/" ++ toString (out.applied n.id)
    let record := fun target part => Record.mk target id m.effective (.part part) (.decided true asOf) (.setoff n.id)
    let rowA := record n.active.target m.activePart
    let rowP := record n.passive.target m.passivePart
    -- Делимость каждого предмета и отсутствие повторного использования
    -- ключа проверяются до публикации обеих записей.
    for row in [rowA,rowP] do
      let d ← out.book.findDuty row.target
      let _ ← d.range row.extent
      if out.book.records.any (fun old => old.target == row.target && old.id == id) then throw (.conflictingEntry id)
    out := {out with book := {out.book with records := rowA :: rowP :: out.book.records},entries := m :: out.entries}
    xs := nextChunk xt x amount
    ys := nextChunk yt y amount
    left := left-amount
  for (target,part,before) in [(n.active.target,s.active,activeBefore),
      (n.passive.target,s.passive,passiveBefore)] do
    let history ← out.book.history target s.decision asOf
    let after ← history.position part s.decision asOf
    if after.outstanding+intended != before then throw .chronology
  return out

private def overlap (a b : Portion) : Bool := max a.lo b.lo < min a.hi b.hi

private def shared [DecidableEq Party] (s t : Stage Party) : Bool :=
  let left := [(s.notice.active.target,s.active),(s.notice.passive.target,s.passive)]
  let right := [(t.notice.active.target,t.active),(t.notice.passive.target,t.passive)]
  left.any (fun (k,p) => right.any (fun (l,q) => k == l && overlap p q))

private def sourceBook (b : Book String Party) (ids : List String) :=
  {b with records := b.records.filter (fun row => match row.ground with
    | .setoff id => !ids.contains id | _ => true)}

private def byDecision (stages : List (Stage Party)) := stages.foldr (insertBy fun x y =>
  x.decision.before y.decision || (x.decision == y.decision && x.effective.before y.effective)) []

/-- Одно рассмотрение всех заявлений, известных на дату оценки. При новой
доставке или новых доказательствах расчёт повторяется из исходной книги.
Заявления, данные заранее, могут сработать по разным частям в разные дни. -/
private def evaluateFor [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party))
    (holder : Notice Party → Party) (asOf : Moment) :
    Except (Issue String) (Result Party) := do
  let notices := declarations.eraseDups
  let ids := notices.map (·.id)
  if let some n := notices.find? (fun n => (ids.filter (· == n.id)).length > 1) then throw (.conflictingEntry n.id)
  let original := sourceBook b ids
  let mut out : Result Party := ⟨asOf,original.throughDate asOf,[]⟩
  if !notices.any (fun n => n.delivered.any (fun when => !asOf.before when)) then return out
  let mut stages := []
  for n in notices do
    stages := (← n.stages original asOf (holder n)) ++ stages
  let ordered := byDecision stages
  let mut pending := ordered
  for _ in [:ordered.length] do
    let s :: tail := pending | break
    let next ← s.post out asOf
    for t in tail do
      if t.decision != s.decision then break
      if t.notice.id == s.notice.id || !shared s t then continue
      let ab ← t.post next asOf
      let ba ← s.post (← t.post out asOf) asOf
      if ab.entries.length != ba.entries.length || !ab.entries.all ba.entries.contains then throw .chronology
    out := next
    pending := tail
  return {out with entries := out.entries.reverse}

def evaluate [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party)) (asOf : Moment) :=
  evaluateFor b declarations (fun n => n.passive.target.creditor) asOf

/-- Расчёт по исходным обязанностям после отдельной проверки принадлежности
уступленной части и условий ст. 412. Адресат заявления остаётся фактическим. -/
def postAssigned [DecidableEq Party] (b : Book String Party) (n : Notice Party) (holder : Party) (asOf : Moment) :=
  evaluateFor b [n] (fun _ => holder) asOf

theorem withoutNotice [DecidableEq Party] (b : Book String Party) (asOf : Moment) :
    (evaluate b [] asOf).map Result.entries = .ok [] := by rfl

theorem withoutDelivery [DecidableEq Party] (b : Book String Party) (n : Notice Party) (asOf : Moment)
    (absent : n.delivered = none) :
    (evaluate b [n] asOf).map Result.entries = .ok [] := by
  simp [evaluate,evaluateFor,Notice.stages,absent,byDecision,List.eraseDups,List.eraseDups.loop,
    bind,Except.bind,pure,Except.pure,Except.map,List.foldr,List.find?,List.filter,List.any,Option.any]

inductive AllocationIssue where
  | history (reason : Issue String)
  | shares (reason : PaymentAllocation.Unresolved)
  deriving DecidableEq

/-- Одно доставленное заявление и два денежных долга, уже способных к
зачёту во всём названном объёме в момент доставки. Очередность между
долгами определена правилами ст. 319.1. Для каждого сохраняется своя
дата обратного действия. -/
def allocateTwo [DecidableEq Party] (b : Book String Party) (n : Notice Party) (second : Claim Party)
    (order : PaymentAllocation.Order) (asOf : Moment) : Except AllocationIssue (Result Party) := do
  let original := sourceBook b [n.id]
  let mut out : Result Party := ⟨asOf,original.throughDate asOf,[]⟩
  let some delivered := n.delivered | return out
  if asOf.before delivered || n.limit == some 0 then return out
  if !(n.active.subject matches .money _) || n.passive.target == second.target then throw (.history .scope)
  if let .only side := order then
    let chosen := match side with | .first => n | .second => {n with passive := second}
    return ← (evaluate original [chosen] asOf).mapError AllocationIssue.history
  let balance ← (original.remaining n.active.target delivered asOf n.active.extent).mapError AllocationIssue.history
  if balance == 0 then return out
  let available := fun (leg : Notice Party) => do
    if leg.permitted asOf == some false then return ([],0)
    let amount ← original.remaining leg.passive.target delivered asOf leg.passive.extent
    if amount == 0 then return ([],0)
    let d ← original.findDuty leg.active.target
    let p ← original.findDuty leg.passive.target
    let x ← d.range leg.active.extent
    let y ← p.range leg.passive.extent
    let stages ← leg.stages original asOf
    if !stages.any (fun s => s.decision == delivered && s.active == x && s.passive == y) then throw (Issue.scope (Key := String))
    return (byDecision (stages.filter (·.decision == delivered)),amount)
  let (aa,a) ← (available n).mapError AllocationIssue.history
  let (pp,p) ← (available {n with passive := second}).mapError AllocationIssue.history
  let debts : PaymentAllocation.Amounts := ⟨a,p⟩
  let total := debts.total
  if total == 0 then return out
  let amount := min (min balance total) (n.limit.getD total)
  let shares ← (order.allocate debts amount).mapError AllocationIssue.shares
  let pieces := [(aa,shares.val.first),(pp,shares.val.second)]
  let pieces := if order == .firstThen .second then pieces.reverse else pieces
  for (stages,quantity) in pieces do
    let limit := out.applied n.id + quantity
    for stage in stages do
      let current := {stage with notice := {stage.notice with limit := some limit}}
      out ← (current.post out asOf).mapError AllocationIssue.history
    if out.applied n.id != limit then throw (.history .chronology)
  return {out with entries := out.entries.reverse}

end Obligations.Setoff
