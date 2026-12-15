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

structure Stage (Party : Type) where
  notice : Notice Party
  permitted : Option Bool
  effective : Moment
  decision : Moment
  active : Portion
  passive : Portion

private def eligiblePart (extent : Portion) (rows : List Delay.Entry) (when : Moment) : Portion :=
  let n := rows.foldl (fun v e => if when.before e.when then v else v+e.amount) 0
  ⟨extent.lo,max extent.lo (min extent.hi n)⟩

def Notice.stages [DecidableEq Party] (n : Notice Party) (b : Book String Party) (asOf : Moment)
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

/-- Начальные записи остаются хвостом книги. Каждая новая пара относится к
одному заявлению, участкам одного сопоставления и одной дате его действия. -/
inductive PairedRecords (base : List (Record String Party)) :
    List (Record String Party) → List Match → Prop where
  | initial : PairedRecords base base []
  | post {rows ms} (prior : PairedRecords base rows ms) (m : Match)
      (active passive : Target String Party) (key : String) (known : Moment)
      (target : m.passiveRef = (passive.contract,passive.duty)) :
      PairedRecords base
        (⟨active,key,m.effective,.part m.activePart,.decided true known,.setoff m.declaration⟩ ::
         ⟨passive,key,m.effective,.part m.passivePart,.decided true known,.setoff m.declaration⟩ :: rows)
        (m :: ms)

structure Working (base : Book String Party) (stamp : Moment) extends Result Party where
  paired : PairedRecords base.records book.records entries
  context : book = {base with records := book.records}
  dated : asOf = stamp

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

def portionUnits (xs : List Portion) := xs.foldl (fun n p => n+(p.hi-p.lo)) 0

private def nextChunk (xs : List Portion) (p : Portion) (amount : Nat) : List Portion :=
  if p.lo+amount < p.hi then ⟨p.lo+amount,p.hi⟩ :: xs else xs

structure Chunk where
  activeStart : Nat
  passiveStart : Nat
  units : Nat

def Chunk.portion (c : Chunk) (active : Bool) : Portion :=
  let lo := if active then c.activeStart else c.passiveStart
  ⟨lo,lo+c.units⟩

/-- Применяет очередную пару частей сразу, сохраняя порядок проверок книги. -/
def postChunks (write : S → Chunk → Except E S) (missing : E) :
    Nat → Nat → List Portion → List Portion → S → Except E S
  | 0,_,_,_,state => .ok state
  | fuel+1,left,xs,ys,state => do
    if left == 0 then return state
    let x :: xt := xs | throw missing
    let y :: yt := ys | throw missing
    let amount := min left (min (x.hi-x.lo) (y.hi-y.lo))
    let next ← write state ⟨x.lo,y.lo,amount⟩
    postChunks write missing fuel (left-amount) (nextChunk xt x amount) (nextChunk yt y amount) next

private theorem portionUnits_cons (p : Portion) (xs : List Portion) :
    portionUnits (p :: xs) = p.hi-p.lo + portionUnits xs := by
  have shift (ys : List Portion) (acc : Nat) :
      ys.foldl (fun n q => n+(q.hi-q.lo)) acc = acc + portionUnits ys := by
    induction ys generalizing acc with
    | nil => simp [portionUnits]
    | cons q qs ih =>
      change qs.foldl _ (acc+_) = acc + qs.foldl _ (0+_)
      rw [ih (acc+_),ih (0+_)]
      omega
  simpa [portionUnits] using shift xs (p.hi-p.lo)

private theorem next_portionUnits (p : Portion) (xs : List Portion) (n : Nat) (fits : n ≤ p.hi-p.lo) :
    n + portionUnits (nextChunk xs p n) = portionUnits (p :: xs) := by
  unfold nextChunk
  split <;> simp only [portionUnits_cons] <;> omega

private theorem postChunks_account (write : S → Chunk → Except E S) (missing : E) (value : S → Nat)
    (credit : Chunk → Nat) (balance : Nat → List Portion → List Portion → Nat)
    (empty : ∀ xs ys, balance 0 xs ys = 0)
    (consume : ∀ left x xt y yt,
      let n := min left (min (x.hi-x.lo) (y.hi-y.lo))
      credit ⟨x.lo,y.lo,n⟩ + balance (left-n) (nextChunk xt x n) (nextChunk yt y n) =
        balance left (x :: xt) (y :: yt))
    (records : ∀ s c next, write s c = .ok next → value next = value s + credit c)
    (fuel left : Nat) (xs ys : List Portion) (s : S)
    (steps : left = 0 ∨ xs.length+ys.length ≤ fuel)
    (active : left ≤ portionUnits xs) (passive : left ≤ portionUnits ys) :
    match postChunks write missing fuel left xs ys s with
    | .ok last => value last = value s + balance left xs ys
    | .error e => ∃ state c, write state c = .error e := by
  induction fuel generalizing left xs ys s with
  | zero =>
    have zero : left = 0 := by
      rcases steps with zero | small
      · exact zero
      · cases xs <;> simp_all [portionUnits] <;> omega
    simp [postChunks,zero,empty]
  | succ fuel ih =>
    by_cases zero : left = 0
    · simp [postChunks,zero,empty,pure,Except.pure]
    · have enough := steps.resolve_left zero
      cases xs with
      | nil => simp [portionUnits] at active; contradiction
      | cons x xt =>
        cases ys with
        | nil => simp [portionUnits] at passive; contradiction
        | cons y yt =>
          let n := min left (min (x.hi-x.lo) (y.hi-y.lo))
          let c := Chunk.mk x.lo y.lo n
          have nx : n ≤ x.hi-x.lo := by dsimp [n]; omega
          have ny : n ≤ y.hi-y.lo := by dsimp [n]; omega
          have advance : left-n = 0 ∨ (nextChunk xt x n).length+(nextChunk yt y n).length ≤ fuel := by
            simp only [List.length_cons] at enough
            by_cases done : left ≤ n
            · exact Or.inl (by omega)
            · right
              dsimp [n] at *
              unfold nextChunk
              split <;> split <;> (try simp only [List.length_cons]) <;> omega
          cases h : write s c with
          | error e =>
            simp [postChunks,zero,← show n = _ from rfl,← show c = _ from rfl,h,bind,Except.bind,pure,Except.pure]
            exact ⟨s,c,h⟩
          | ok next =>
            have xcap := next_portionUnits x xt n nx
            have ycap := next_portionUnits y yt n ny
            have tail := ih (left-n) _ _ next advance (by omega) (by omega)
            have step := records s c next h
            have accounted := consume left x xt y yt
            change credit c + balance (left-n) (nextChunk xt x n) (nextChunk yt y n) =
              balance left (x :: xt) (y :: yt) at accounted
            have total : value next + balance (left-n) (nextChunk xt x n) (nextChunk yt y n) =
                value s + balance left (x :: xt) (y :: yt) := by omega
            rw [total] at tail
            simpa [postChunks,zero,← show n = _ from rfl,← show c = _ from rfl,h,bind,Except.bind,pure,Except.pure] using tail

/-- При достаточном запасе единиц и штатном числе шагов проводка
исчерпывает назначенную сумму. Возможная ошибка происходит при записи пары. -/
theorem postChunks_exhaust (write : S → Chunk → Except E S) (missing : E) (value : S → Nat)
    (records : ∀ s c next, write s c = .ok next → value next = value s + c.units)
    (fuel left : Nat) (xs ys : List Portion) (s : S)
    (steps : left = 0 ∨ xs.length+ys.length ≤ fuel)
    (active : left ≤ portionUnits xs) (passive : left ≤ portionUnits ys) :
    match postChunks write missing fuel left xs ys s with
    | .ok last => value last = value s + left
    | .error e => ∃ state c, write state c = .error e := by
  apply postChunks_account write missing value Chunk.units (fun left _ _ => left) (fun _ _ => rfl) ?_
    records fuel left xs ys s steps active passive
  intro left x xt y yt
  dsimp only
  omega

private theorem split_count (q : Portion) (qs : List Portion) (n u : Nat) (fits : n ≤ q.hi-q.lo) :
    (if (Portion.mk q.lo (q.lo+n)).has u then 1 else 0) +
      ((nextChunk qs q n).filter (·.has u)).length =
      (((q :: qs).filter (·.has u)).length) := by
  by_cases retained : q.lo+n < q.hi <;>
    by_cases left : q.lo ≤ u <;> by_cases mid : q.lo+n ≤ u <;> by_cases before : u < q.lo+n <;> by_cases right : u < q.hi <;> (try omega) <;>
    simp [nextChunk,retained,Portion.has,List.filter,left,mid,before,right] <;> omega

/-- На каждой стороне число новых проводок одной единицы ограничено числом
её вхождений в исходный список доступных участков. -/
theorem postChunks_bound (write : S → Chunk → Except E S) (missing : E) (value : S → Nat)
    (side : Bool) (u : Nat) (records : ∀ s c next, write s c = .ok next →
      value next = value s + (if (c.portion side).has u then 1 else 0))
    (fuel left : Nat) (xs ys : List Portion) (s last : S)
    (run : postChunks write missing fuel left xs ys s = .ok last) :
    value s ≤ value last ∧ value last ≤ value s + (((if side then xs else ys).filter (·.has u)).length) := by
  induction fuel generalizing left xs ys s with
  | zero => cases run; exact ⟨Nat.le_refl _,by omega⟩
  | succ fuel ih =>
    by_cases empty : left = 0
    · simp [postChunks,empty] at run
      cases run
      exact ⟨Nat.le_refl _,by omega⟩
    · cases xs with
      | nil => simp [postChunks,empty,throw,MonadExceptOf.throw] at run
      | cons x xt =>
        cases ys with
        | nil => simp [postChunks,empty,throw,MonadExceptOf.throw] at run
        | cons y yt =>
          let n := min left (min (x.hi-x.lo) (y.hi-y.lo))
          let c := Chunk.mk x.lo y.lo n
          cases h : write s c with
          | error e => simp [postChunks,empty,← show n = _ from rfl,← show c = _ from rfl,h,bind,Except.bind,pure,Except.pure] at run
          | ok next =>
            have step := records s c next h
            have tail : postChunks write missing fuel (left-n) (nextChunk xt x n) (nextChunk yt y n) next = .ok last := by
              simpa [postChunks,empty,← show n = _ from rfl,← show c = _ from rfl,h,bind,Except.bind,pure,Except.pure] using run
            obtain ⟨lower,upper⟩ := ih _ _ _ _ tail
            refine ⟨by omega,?_⟩
            cases side
            · have pieces := split_count y yt n u (by dsimp [n]; omega)
              change value last ≤ value s + ((y :: yt).filter (·.has u)).length
              simp only [Bool.false_eq_true,if_false] at upper
              change value next = value s + (if (Portion.mk y.lo (y.lo+n)).has u then 1 else 0) at step
              omega
            · have pieces := split_count x xt n u (by dsimp [n]; omega)
              change value last ≤ value s + ((x :: xt).filter (·.has u)).length
              simp only [if_true] at upper
              change value next = value s + (if (Portion.mk x.lo (x.lo+n)).has u then 1 else 0) at step
              omega

def Match.unitCount (entries : List Match) (side : Bool) (u : Nat) :=
  (entries.filter fun m => (if side then m.activePart else m.passivePart).has u).length

def Chunk.Records (c : Chunk) (prior next : List Match) : Prop :=
  ∀ side u, Match.unitCount next side u = Match.unitCount prior side u +
    (if (c.portion side).has u then 1 else 0)

def packJournal {S E : Type} (entries : S → List Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (xs ys : List Portion) (s : S) :=
  postChunks (fun state c => (write state c).map Subtype.val) missing fuel left xs ys s

theorem packJournal_bounds {S E : Type} (entries : S → List Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (xs ys : List Portion) (s last : S)
    (run : packJournal entries write missing fuel left xs ys s = .ok last) (side : Bool) (u : Nat) :
    Match.unitCount (entries s) side u ≤ Match.unitCount (entries last) side u ∧
    Match.unitCount (entries last) side u ≤ Match.unitCount (entries s) side u +
      (((if side then xs else ys).filter (·.has u)).length) := by
  apply postChunks_bound _ missing (fun t => Match.unitCount (entries t) side u) side u ?_ fuel left xs ys s last run
  intro state c next h
  cases hw : write state c with
  | error e => simp [hw,Except.map] at h
  | ok t =>
    simp [hw,Except.map] at h
    cases h
    exact t.property side u

theorem packJournal_bound {S E : Type} (entries : S → List Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (fuel left : Nat) (xs ys : List Portion) (s last : S)
    (run : packJournal entries write missing fuel left xs ys s = .ok last) (side : Bool) (u : Nat) :
    Match.unitCount (entries last) side u ≤ Match.unitCount (entries s) side u +
      (((if side then xs else ys).filter (·.has u)).length) :=
  (packJournal_bounds entries write missing fuel left xs ys s last run side u).2

/-- Число вхождений единицы в первые limit доступных единиц списка.
Внутри каждого участка раньше расходуются единицы с меньшим номером. -/
def prefixHits (u : Nat) : Nat → List Portion → Nat
  | _,[] => 0
  | limit,q :: qs =>
    let n := min limit (q.hi-q.lo)
    (if (Portion.mk q.lo (q.lo+n)).has u then 1 else 0) + prefixHits u (limit-n) qs

private theorem prefix_zero (u : Nat) (xs : List Portion) : prefixHits u 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    simp [prefixHits,ih,Portion.has]

theorem prefix_all (u limit : Nat) (xs : List Portion) (enough : portionUnits xs ≤ limit) :
    prefixHits u limit xs = (xs.filter (·.has u)).length := by
  induction xs generalizing limit with
  | nil => rfl
  | cons q qs ih =>
    rw [portionUnits_cons] at enough
    have cap : min limit (q.hi-q.lo) = q.hi-q.lo := by omega
    have same : (Portion.mk q.lo (q.lo+(q.hi-q.lo))).has u = q.has u := by
      simp only [Portion.has]
      by_cases good : q.lo ≤ q.hi
      · rw [show q.lo+(q.hi-q.lo) = q.hi by omega]
      · by_cases inside : q.lo ≤ u <;> simp [inside] <;> omega
    simp only [prefixHits,cap,same,ih (limit-(q.hi-q.lo)) (by omega)]
    cases hit : q.has u <;> simp [List.filter,hit,Nat.add_comm]

private theorem prefix_step (u left n : Nat) (q : Portion) (qs : List Portion)
    (fits : n ≤ q.hi-q.lo) (budget : n ≤ left) :
    (if (Portion.mk q.lo (q.lo+n)).has u then 1 else 0) + prefixHits u (left-n) (nextChunk qs q n) =
      prefixHits u left (q :: qs) := by
  by_cases kept : q.lo+n < q.hi
  · have size : min (left-n) (q.hi-(q.lo+n)) + n = min left (q.hi-q.lo) := by omega
    have same : left-n-min (left-n) (q.hi-(q.lo+n)) = left-min left (q.hi-q.lo) := by omega
    simp only [nextChunk,kept,if_true,prefixHits,same,Portion.has,Bool.and_eq_true,decide_eq_true_eq]
    split <;> split <;> split <;> omega
  · have size : min left (q.hi-q.lo) = n := by omega
    simp only [nextChunk,kept,if_false,prefixHits,size]

/-- Распределение погашает точный начальный сегмент каждого списка даже
когда встречные участки разбивают один участок на несколько сопоставлений. -/
theorem packJournal_prefix {S E : Type} (entries : S → List Match)
    (write : (s : S) → (c : Chunk) → Except E {t : S // c.Records (entries s) (entries t)})
    (missing : E) (left : Nat) (xs ys : List Portion) (s last : S)
    (active : left ≤ portionUnits xs) (passive : left ≤ portionUnits ys)
    (run : packJournal entries write missing (xs.length+ys.length) left xs ys s = .ok last)
    (side : Bool) (u : Nat) :
    Match.unitCount (entries last) side u = Match.unitCount (entries s) side u +
      prefixHits u left (if side then xs else ys) := by
  let value := fun s => Match.unitCount (entries s) side u
  let credit := fun (c : Chunk) => if (c.portion side).has u then 1 else 0
  let balance := fun n (a b : List Portion) => prefixHits u n (if side then a else b)
  let applyChunk := fun s c => (write s c).map Subtype.val
  have consume (n : Nat) (x : Portion) (xt : List Portion) (y : Portion) (yt : List Portion) :
      let amount := min n (min (x.hi-x.lo) (y.hi-y.lo))
      credit ⟨x.lo,y.lo,amount⟩ + balance (n-amount) (nextChunk xt x amount) (nextChunk yt y amount) =
        balance n (x :: xt) (y :: yt) := by
    cases side
    · exact prefix_step u n (min n (min (x.hi-x.lo) (y.hi-y.lo))) y yt (by omega) (by omega)
    · exact prefix_step u n (min n (min (x.hi-x.lo) (y.hi-y.lo))) x xt (by omega) (by omega)
  have record (state : S) (c : Chunk) (next : S) (h : applyChunk state c = .ok next) :
      value next = value state + credit c := by
    cases hw : write state c with
    | error err => simp [applyChunk,hw,Except.map] at h
    | ok t =>
      simp [applyChunk,hw,Except.map] at h
      exact h ▸ t.property side u
  have exactHits := postChunks_account applyChunk missing value credit balance
    (fun a b => prefix_zero u _) consume record (xs.length+ys.length) left xs ys s
    (.inr (Nat.le_refl _)) active passive
  change postChunks applyChunk missing _ _ _ _ _ = .ok last at run
  rw [run] at exactHits
  exact exactHits

/-- Максимальная сумма одного этапа после ранее проведённых частей заявления. -/
def availableAmount (limit : Option Nat) (used : Nat) (xs ys : List Portion) : Nat :=
  let room := min (portionUnits xs) (portionUnits ys)
  min room (limit.elim room (· - used))

theorem fits_available (limit : Option Nat) (used requested : Nat) (xs ys : List Portion) :
    requested ≤ availableAmount limit used xs ys ↔ requested ≤ portionUnits xs ∧
      requested ≤ portionUnits ys ∧ ∀ cap ∈ limit.toList, requested ≤ cap-used := by
  cases limit with
  | none => simp [availableAmount,Option.elim]; omega
  | some cap => simp [availableAmount,Option.elim]; omega

/-- Если каждая допустимая операция записи проходит, распределение
завершается на любом числе участков и исчерпывает доступную сумму. -/
theorem post_available_total (write : S → Chunk → Except E S) (missing : E) (value : S → Nat)
    (records : ∀ s c next, write s c = .ok next → value next = value s + c.units)
    (accepts : ∀ s c, ∃ t, write s c = .ok t) (limit : Option Nat) (xs ys : List Portion) (s : S) :
    ∃ last, postChunks write missing (xs.length+ys.length) (availableAmount limit (value s) xs ys) xs ys s = .ok last ∧
      value last = value s + availableAmount limit (value s) xs ys := by
  let left := availableAmount limit (value s) xs ys
  have result := postChunks_exhaust write missing value records (xs.length+ys.length) left xs ys s
    (.inr (Nat.le_refl _)) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  cases h : postChunks write missing (xs.length+ys.length) left xs ys s with
  | ok last => rw [h] at result; exact ⟨last,rfl,result⟩
  | error e =>
    rw [h] at result
    obtain ⟨state,c,failed⟩ := result
    obtain ⟨_,ok⟩ := accepts state c
    rw [ok] at failed
    contradiction

/-- Сумма всех сопоставлений завершённого этапа увеличивается ровно на
доступную сумму. Проверка записи каждой пары остаётся у вызывающей стороны. -/
def packAvailable {S E : Type} (entries : S → List Match) (value : S → Nat)
    (write : (s : S) → (c : Chunk) → Except E {t : S //
      c.Records (entries s) (entries t) ∧ value t = value s + c.units})
    (missing : E) (limit : Option Nat) (xs ys : List Portion) (s : S) :
    Except E {last : S // value last = value s + availableAmount limit (value s) xs ys ∧
      ∀ side u, Match.unitCount (entries last) side u = Match.unitCount (entries s) side u +
        prefixHits u (availableAmount limit (value s) xs ys) (if side then xs else ys)} := do
  let left := availableAmount limit (value s) xs ys
  let record (state : S) (c : Chunk) := (write state c).map
    (fun t => (⟨t.val,t.property.1⟩ : {t : S // c.Records (entries state) (entries t)}))
  let applyChunk (state : S) (c : Chunk) := (record state c).map Subtype.val
  have increments (state : S) (c : Chunk) (next : S) (h : applyChunk state c = .ok next) :
      value next = value state + c.units := by
    cases hw : write state c with
    | error err => simp [applyChunk,record,hw,Except.map] at h
    | ok t =>
      simp [applyChunk,record,hw,Except.map] at h
      exact h ▸ t.property.2
  have exactAmount := postChunks_exhaust applyChunk missing value increments (xs.length+ys.length) left xs ys s
    (.inr (Nat.le_refl _)) (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  match h : packJournal entries record missing (xs.length+ys.length) left xs ys s with
  | .error e => throw e
  | .ok last =>
    return ⟨last,by
      change postChunks applyChunk missing (xs.length+ys.length) left xs ys s = .ok last at h
      rw [h] at exactAmount
      exact exactAmount,packJournal_prefix entries record missing left xs ys s last
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
        (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)) h⟩

private theorem match_sum_shift (ms : List Match) (acc : Nat) :
    ms.foldl (fun n x => n+x.units) acc = acc + ms.foldl (fun n x => n+x.units) 0 := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    simp only [List.foldl_cons]
    rw [ih (acc+m.units),ih (0+m.units)]
    omega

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
    (posted : List Match) (when : Moment) (orderedPayments : Bool) : Option (Delay.Case String Party) := Id.run do
  let fromHere := fun (e : Delay.EndOfPerformance String Party) => b.records.any (fun row =>
    row.target == Target.ofRef e.ref && row.id == e.id && posted.any (fun m =>
      m.decision == when && row.ground == .setoff m.declaration))
  let payments := if orderedPayments then c.schedule.paid else c.schedule.paid.filter (fun p => p.when != when || p.amount == 0)
  let ends := c.ends.filter (fun e => e.ref != c.schedule.ref || e.when != when || fromHere e)
  if payments.length == c.schedule.paid.length && ends.length == c.ends.length then return none
  return some {c with schedule := {c.schedule with paid := payments},ends}

/-- Складываем только части, сохранявшиеся при действии заявления. Поэтому
более ранние платежи сохраняются даже при обратном действии зачёта. -/
-- В отдельной реконструкции все платежи в этот момент уже упорядочены
-- относительно решения. В книгу включаются только предшествующие платежи.
def Stage.postWithOrder (orderedPayments : Bool) [DecidableEq Party] (s : Stage Party) {base : Book String Party} {stamp : Moment} (r : Working base stamp) (asOf : Moment) :
    Except (Issue String) (Working base stamp) := do
  let n := s.notice
  let used := r.applied n.id
  if n.limit.any (· ≤ used) then return r
  let a ← r.book.history n.active.target s.decision asOf
  let p ← r.book.history n.passive.target s.decision asOf
  let xs ← a.openParts s.active s.decision asOf
  let ys ← p.openParts s.passive s.decision asOf
  let size := availableAmount n.limit used
  let activeBefore := portionUnits xs
  let passiveBefore := portionUnits ys
  let intended := size xs ys
  let left := intended
  let ca := withoutConcurrent a r.book r.entries s.decision orderedPayments
  let cp := withoutConcurrent p r.book r.entries s.decision orderedPayments
  if ca.isSome || cp.isSome then
    let beforeA ← ca.elim (pure xs) (fun c => c.openParts s.active s.decision asOf)
    let beforeP ← cp.elim (pure ys) (fun c => c.openParts s.passive s.decision asOf)
    let possible := size beforeA beforeP
    if possible != left || firstUnits xs left != firstUnits beforeA possible ||
        firstUnits ys left != firstUnits beforeP possible then throw .chronology
  if left == 0 then return r
  if s.permitted.isNone then throw (.factNeeded n.id)
  let write (out : Working base stamp) (chunk : Chunk) : Except (Issue String)
      {t : Working base stamp // chunk.Records out.entries t.entries ∧
       t.applied n.id = out.applied n.id + chunk.units} := do
    let m : Match := ⟨n.id,s.effective,s.decision,chunk.activeStart,chunk.passiveStart,chunk.units,
      (n.passive.target.contract,n.passive.target.duty)⟩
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
    let next : Working base stamp := {out with
      book := {out.book with records := rowA :: rowP :: out.book.records},entries := m :: out.entries,
      paired := .post out.paired m n.active.target n.passive.target id asOf rfl,
      context := congrArg (fun b : Book String Party => {b with records := rowA :: rowP :: out.book.records}) out.context}
    return ⟨next, by
      intro side u
      change Match.unitCount (m :: out.entries) side u = _
      cases side <;> simp [Match.unitCount,List.filter,Chunk.portion,m,Match.activePart,Match.passivePart] <;> split <;> simp_all, by
      change ((m :: out.entries).filter (·.declaration == n.id)).foldl _ 0 = _
      simp only [List.filter,m,beq_self_eq_true,ite_true,List.foldl_cons,Nat.zero_add]
      rw [match_sum_shift]
      exact Nat.add_comm _ _⟩
  let packed ← packAvailable (fun (t : Working base stamp) => t.entries) (fun t => t.applied n.id) write .scope n.limit xs ys r
  let out := packed.val
  for (target,part,before) in [(n.active.target,s.active,activeBefore),
      (n.passive.target,s.passive,passiveBefore)] do
    let history ← out.book.history target s.decision asOf
    let after ← history.position part s.decision asOf
    if after.outstanding+intended != before then throw .chronology
  return out

def Stage.post [DecidableEq Party] (s : Stage Party) {base : Book String Party} {stamp : Moment} (r : Working base stamp) (asOf : Moment) :
    Except (Issue String) (Working base stamp) :=
  s.postWithOrder false r asOf

private def overlap (a b : Portion) : Bool := max a.lo b.lo < min a.hi b.hi

private def shared [DecidableEq Party] (s t : Stage Party) : Bool :=
  let left := [(s.notice.active.target,s.active),(s.notice.passive.target,s.passive)]
  let right := [(t.notice.active.target,t.active),(t.notice.passive.target,t.passive)]
  left.any (fun (k,p) => right.any (fun (l,q) => k == l && overlap p q))

def sourceBook (b : Book String Party) (ids : List String) :=
  {b with records := b.records.filter (fun row => match row.ground with
    | .setoff id => !ids.contains id | _ => true)}

def Stage.earlier (x y : Stage Party) :=
  x.decision.before y.decision || (x.decision == y.decision && x.effective.before y.effective)

def byDecision (stages : List (Stage Party)) := stages.foldr (insertBy Stage.earlier) []

/-- Для всякой пары этапов более поздний в списке не имеет более ранней
даты решения, а при равной дате решения — более ранней даты действия. -/
def Chronological : List (Stage Party) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y.earlier x = false) ∧ Chronological xs

private theorem earlier_spec (x y : Stage Party) : x.earlier y = true ↔
    x.decision.day < y.decision.day ∨
    (x.decision.day = y.decision.day ∧ (x.decision.withinDay < y.decision.withinDay ∨
    (x.decision.withinDay = y.decision.withinDay ∧ (x.effective.day < y.effective.day ∨
    (x.effective.day = y.effective.day ∧ x.effective.withinDay < y.effective.withinDay))))) := by
  simp [Stage.earlier,Moment.before]
  constructor <;> intro h
  · rcases h with (small | ⟨eq,small⟩) | ⟨eq,rest⟩
    · exact .inl small
    · exact .inr ⟨eq,.inl small⟩
    · simp [eq,rest]
  · rcases h with small | ⟨eq,small | ⟨withinDay,rest⟩⟩
    · exact .inl (.inl small)
    · exact .inl (.inr ⟨eq,small⟩)
    · have eqMoment : x.decision = y.decision := by
        have ext (a b : Moment) : a.day = b.day → a.withinDay = b.withinDay → a = b := by
          cases a; cases b; simp; exact And.intro
        exact ext _ _ eq withinDay
      exact .inr ⟨eqMoment,rest⟩

private theorem insert_members (x y : α) (xs : List α) (before : α → α → Bool) :
    y ∈ insertBy before x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertBy]
  | cons z zs ih =>
    cases h : before x z <;> simp [insertBy,h,List.mem_cons,ih,or_left_comm,or_assoc]

private theorem insert_ordered (x : Stage Party) (xs : List (Stage Party)) (sorted : Chronological xs) :
    Chronological (insertBy Stage.earlier x xs) := by
  induction xs with
  | nil => simp [insertBy,Chronological]
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := sorted
    cases h : x.earlier y with
    | false =>
      simp only [insertBy,h,if_false,Bool.false_eq_true]
      refine ⟨?_,ih tail⟩
      intro z mem
      rcases (insert_members _ _ _ _).mp mem with rfl | old
      · exact h
      · exact head z old
    | true =>
      simp only [insertBy,h,if_true]
      refine ⟨?_,head,tail⟩
      intro z mem
      have xy := (earlier_spec _ _).mp h
      cases hz : z.earlier x with
      | false => rfl
      | true =>
        have zx := (earlier_spec _ _).mp hz
        rcases List.mem_cons.mp mem with rfl | old
        · omega
        · have zy : z.earlier y = true := (earlier_spec _ _).mpr (by omega)
          rw [head z old] at zy
          contradiction

theorem byDecision_ordered (xs : List (Stage Party)) : Chronological (byDecision xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insert_ordered x _ ih

theorem byDecision_count (xs : List (Stage Party)) (select : Stage Party → Bool) :
    ((byDecision xs).filter select).length = (xs.filter select).length := by
  have count (x : Stage Party) (ys : List (Stage Party)) :
      ((insertBy Stage.earlier x ys).filter select).length =
        (if select x then 1 else 0) + (ys.filter select).length := by
    induction ys with
    | nil => cases h : select x <;> simp [insertBy,List.filter,h]
    | cons y ys ih =>
      cases earlier : x.earlier y <;> cases hx : select x <;> cases hy : select y <;>
        simp [insertBy,earlier,List.filter,hx,hy,ih] <;> omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((insertBy Stage.earlier x (byDecision xs)).filter select).length = _
    rw [count,ih]
    cases h : select x <;> simp [List.filter,h,Nat.add_comm]

def collectStages [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party))
    (holder : Notice Party → Party) (asOf : Moment) : Except (Issue String) (List (Stage Party)) := do
  let notices := declarations.eraseDups
  let ids := notices.map (·.id)
  if let some n := notices.find? (fun n => (ids.filter (· == n.id)).length > 1) then throw (.conflictingEntry n.id)
  let original := sourceBook b ids
  if !notices.any (fun n => n.delivered.any (fun when => !asOf.before when)) then return []
  let mut stages := []
  for n in notices do
    stages := (← n.stages original asOf (holder n)) ++ stages
  return stages

private def removeOnce [DecidableEq α] (x : α) : List α → Option (List α)
  | [] => none
  | y :: ys => if x = y then some ys else (removeOnce x ys).map (y :: ·)

private theorem removeOnce_count [DecidableEq α] (x : α) (ys rest : List α) (f : α → Bool)
    (removed : removeOnce x ys = some rest) :
    (ys.filter f).length = (if f x then 1 else 0) + (rest.filter f).length := by
  induction ys generalizing rest with
  | nil => cases removed
  | cons y ys ih =>
    by_cases same : x = y
    · subst y
      simp [removeOnce] at removed
      subst rest
      cases h : f x <;> simp [List.filter,h,Nat.add_comm]
    · cases h : removeOnce x ys with
      | none => simp [removeOnce,same,h] at removed
      | some zs =>
        simp [removeOnce,same,h] at removed
        subst rest
        have tail := ih _ h
        cases fy : f y <;> simp [List.filter,fy,tail,Nat.add_assoc]

/-- Сравнение двух последовательностей проводок с учётом числа повторов. -/
def samePostings [DecidableEq α] : List α → List α → Bool
  | [],ys => ys.isEmpty
  | x :: xs,ys =>
    match removeOnce x ys with
    | none => false
    | some rest => samePostings xs rest

theorem samePostings_count [DecidableEq α] (xs ys : List α) (f : α → Bool) (agree : samePostings xs ys = true) :
    (xs.filter f).length = (ys.filter f).length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [samePostings,List.isEmpty]
  | cons x xs ih =>
    cases h : removeOnce x ys with
    | none => simp [samePostings,h] at agree
    | some rest =>
      have tail := ih rest (by simpa [samePostings,h] using agree)
      rw [removeOnce_count x ys rest f h]
      cases hit : f x <;> simp [List.filter,hit,tail,Nat.add_comm]

theorem samePostings_iff [DecidableEq α] (xs ys : List α) :
    samePostings xs ys = true ↔ ∀ f : α → Bool, (xs.filter f).length = (ys.filter f).length := by
  refine ⟨fun h f => samePostings_count xs ys f h,?_⟩
  intro equal
  have absent (x : α) (zs : List α) (h : removeOnce x zs = none) :
      (zs.filter (fun y => decide (x = y))).length = 0 := by
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      by_cases eq : x = z
      · simp [removeOnce,eq] at h
      · cases old : removeOnce x zs with
        | none => simpa [List.filter,eq] using ih old
        | some rest => simp [removeOnce,eq,old] at h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have := equal (fun _ => true)
      simp [List.filter] at this
  | cons x xs ih =>
    cases h : removeOnce x ys with
    | none =>
      have count := equal (fun y => decide (x = y))
      rw [absent x ys h] at count
      simp [List.filter] at count
    | some rest =>
      simp only [samePostings,h]
      apply ih
      intro f
      have count := equal f
      rw [removeOnce_count x ys rest f h] at count
      cases yes : f x <;> simp [List.filter,yes,Nat.add_comm] at count <;> omega

/-- При перестановке двух конкурирующих этапов сравниваются и сопоставления,
и записи по конкретным требованиям в получившихся книгах. -/
def Result.agreesOnPostings [DecidableEq Party] (a b : Result Party) : Bool :=
  samePostings a.entries b.entries && samePostings a.book.records b.book.records

theorem Result.agreesOnPostings_counts [DecidableEq Party] (a b : Result Party)
    (agree : a.agreesOnPostings b = true) (entries : Match → Bool) (rows : Record String Party → Bool) :
    (a.entries.filter entries).length = (b.entries.filter entries).length ∧
    (a.book.records.filter rows).length = (b.book.records.filter rows).length := by
  simp only [Result.agreesOnPostings,Bool.and_eq_true] at agree
  exact ⟨samePostings_count _ _ _ agree.1,samePostings_count _ _ _ agree.2⟩

private def PairAgrees [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s t : Stage Party)
    (out next : Working base stamp) (asOf : Moment) : Prop :=
  ∃ ab mid ba, t.post next asOf = .ok ab ∧ t.post out asOf = .ok mid ∧ s.post mid asOf = .ok ba ∧
    ab.toResult.agreesOnPostings ba.toResult = true

private def checkPair [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s t : Stage Party)
    (out next : Working base stamp) (asOf : Moment) : Except (Issue String) Unit := do
  let ab ← t.post next asOf
  let ba ← s.post (← t.post out asOf) asOf
  if !ab.toResult.agreesOnPostings ba.toResult then throw .chronology

private theorem checkPair_agrees [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s t : Stage Party)
    (out next : Working base stamp) (asOf : Moment) (ok : checkPair s t out next asOf = .ok ()) :
    PairAgrees s t out next asOf := by
  cases h : t.post next asOf with
  | error err => simp [checkPair,h,bind,Except.bind] at ok
  | ok ab =>
    cases k : t.post out asOf with
    | error err => simp [checkPair,h,k,bind,Except.bind] at ok
    | ok mid =>
      cases m : s.post mid asOf with
      | error err => simp [checkPair,h,k,m,bind,Except.bind] at ok
      | ok ba =>
        refine ⟨ab,mid,ba,h,k,m,?_⟩
        cases agree : ab.toResult.agreesOnPostings ba.toResult with
        | true => rfl
        | false => simp [checkPair,h,k,m,agree,bind,Except.bind,throw,MonadExceptOf.throw] at ok

private def checkConcurrent [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s : Stage Party)
    (out next : Working base stamp) (asOf : Moment) : List (Stage Party) → Except (Issue String) Unit
  | [] => .ok ()
  | t :: ts => do
    if t.decision != s.decision then return ()
    if !(t.notice.id == s.notice.id || !shared s t) then checkPair s t out next asOf
    checkConcurrent s out next asOf ts

private theorem no_return_to_date (s t u : Stage Party) (different : t.decision ≠ s.decision)
    (afterS : t.earlier s = false) (afterT : u.earlier t = false) : u.decision ≠ s.decision := by
  intro same
  have limits (a b : Stage Party) (order : a.earlier b = false) :
      b.decision.day < a.decision.day ∨ b.decision.day = a.decision.day ∧ b.decision.withinDay ≤ a.decision.withinDay := by
    have cannot : ¬ a.earlier b = true := by simp [order]
    rw [earlier_spec] at cannot
    omega
  have ts := limits t s afterS
  have ut := limits u t afterT
  rw [same] at ut
  have eq (a b : Moment) : a.day = b.day → a.withinDay = b.withinDay → a = b := by
    cases a; cases b; simp; exact And.intro
  exact different (eq _ _ (by omega) (by omega))

private def TiesAgree [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s : Stage Party)
    (ts : List (Stage Party)) (out next : Working base stamp) (asOf : Moment) : Prop :=
  ∀ t ∈ ts, t.decision = s.decision → t.notice.id ≠ s.notice.id → shared s t = true → PairAgrees s t out next asOf

private theorem checkConcurrent_all [DecidableEq Party] {base : Book String Party} {stamp : Moment} (s : Stage Party)
    (ts : List (Stage Party)) (out next : Working base stamp) (asOf : Moment) (sorted : Chronological (s :: ts))
    (ok : checkConcurrent s out next asOf ts = .ok ()) : TiesAgree s ts out next asOf := by
  induction ts with
  | nil => intro t mem; cases mem
  | cons t ts ih =>
    obtain ⟨all,head,tail⟩ := sorted
    have ordered : Chronological (s :: ts) := ⟨fun u mem => all u (List.mem_cons_of_mem _ mem),tail⟩
    by_cases date : t.decision = s.decision
    · by_cases ignores : t.notice.id = s.notice.id ∨ shared s t = false
      · have tailOK : checkConcurrent s out next asOf ts = .ok () := by
          rcases ignores with id | disjoint
          · simpa [checkConcurrent,date,id,bind,Except.bind,pure,Except.pure] using ok
          · simpa [checkConcurrent,date,disjoint,bind,Except.bind,pure,Except.pure] using ok
        intro u member same id overlap
        rcases List.mem_cons.mp member with rfl | rest
        · rcases ignores with dup | no <;> simp_all
        · exact ih ordered tailOK u rest same id overlap
      · have id : t.notice.id ≠ s.notice.id := fun eq => ignores (.inl eq)
        have shared' : shared s t = true := by cases h : shared s t <;> simp_all
        cases pair : checkPair s t out next asOf with
        | error err => simp [checkConcurrent,date,id,shared',pair,bind,Except.bind,pure,Except.pure] at ok
        | ok unit =>
          cases unit
          have tailOK : checkConcurrent s out next asOf ts = .ok () := by
            simpa [checkConcurrent,date,id,shared',pair,bind,Except.bind,pure,Except.pure] using ok
          intro u member same other overlap
          rcases List.mem_cons.mp member with rfl | rest
          · exact checkPair_agrees _ _ _ _ _ pair
          · exact ih ordered tailOK u rest same other overlap
    · intro u member same
      rcases List.mem_cons.mp member with rfl | rest
      · contradiction
      · exact False.elim (no_return_to_date s t u date (all t (.head _)) (head u rest) same)

def PostedInSequence [DecidableEq Party] {base : Book String Party} {stamp : Moment} (asOf : Moment) :
    List (Stage Party) → Working base stamp → Working base stamp → Prop
  | [],start,last => start = last
  | s :: tail,start,last => ∃ next, s.post start asOf = .ok next ∧
      TiesAgree s tail start next asOf ∧ PostedInSequence asOf tail next last

private def runSchedule [DecidableEq Party] {base : Book String Party} {stamp : Moment} (asOf : Moment) :
    List (Stage Party) → Working base stamp → Except (Issue String) (Working base stamp)
  | [],out => .ok out
  | s :: tail,out => do
    let next ← s.post out asOf
    checkConcurrent s out next asOf tail
    runSchedule asOf tail next

private theorem runSchedule_replay [DecidableEq Party] {base : Book String Party} {stamp : Moment} (asOf : Moment)
    (xs : List (Stage Party)) (start last : Working base stamp) (sorted : Chronological xs)
    (ran : runSchedule asOf xs start = .ok last) : PostedInSequence asOf xs start last := by
  induction xs generalizing start with
  | nil => exact Except.ok.inj ran
  | cons s tail ih =>
    cases h : s.post start asOf with
    | error err => simp [runSchedule,h,bind,Except.bind] at ran
    | ok next =>
      cases checks : checkConcurrent s start next asOf tail with
      | error err => simp [runSchedule,h,checks,bind,Except.bind] at ran
      | ok unit =>
        cases unit
        simp only [runSchedule,h,checks,bind,Except.bind] at ran
        exact ⟨next,h,checkConcurrent_all s tail start next asOf sorted checks,ih next sorted.2 ran⟩

private def startingBook [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (asOf : Moment) :=
  (sourceBook b (ns.eraseDups.map (·.id))).throughDate asOf

private def startWorking (base : Book String Party) (asOf : Moment) : Working base asOf :=
  ⟨⟨asOf,base,[]⟩,.initial,rfl,rfl⟩

/-- Одно рассмотрение всех заявлений, известных на дату оценки. При новой
доставке или новых доказательствах расчёт повторяется из исходной книги.
Заявления, данные заранее, могут сработать по разным частям в разные дни. -/
private def evaluatePaired [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party))
    (holder : Notice Party → Party) (asOf : Moment) :
    Except (Issue String) (Working (startingBook b declarations asOf) asOf) := do
  let stages ← collectStages b declarations holder asOf
  runSchedule asOf (byDecision stages) (startWorking _ asOf)

private def Working.finish {base : Book String Party} {stamp : Moment} (out : Working base stamp) : Result Party :=
  {out.toResult with entries := out.entries.reverse}

private def evaluateFor [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party))
    (holder : Notice Party → Party) (asOf : Moment) :=
  (evaluatePaired b declarations holder asOf).map Working.finish

def evaluate [DecidableEq Party] (b : Book String Party) (declarations : List (Notice Party)) (asOf : Moment) :=
  evaluateFor b declarations (fun n => n.passive.target.creditor) asOf

/-- Последовательная проводка перечисленных этапов, начиная с исходной
книги пересчёта и передавая результат предыдущего этапа следующему. -/
def ReplayedInOrder [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (asOf : Moment) (xs : List (Stage Party)) (out : Result Party) : Prop :=
  ∃ last, PostedInSequence asOf xs (startWorking (startingBook b ns asOf) asOf) last ∧ last.finish = out

def noticeStages [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (asOf : Moment) :=
  collectStages b ns (fun n => n.passive.target.creditor) asOf

private def replayOrder [DecidableEq Party] {base : Book String Party} {stamp : Moment} (seen : Moment) :
    List (Stage Party) → Working base stamp → Except (Issue String) (Working base stamp)
  | [],s => .ok s
  | x :: xs,s => do replayOrder seen xs (← x.post s seen)

/-- Чтение результата конкретного порядка этапов. Ошибка проводки остаётся
частью результата наблюдения. -/
def stageOrderRead [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (seen : Moment)
    (observe : Result Party → α) (stages : List (Stage Party)) : Except (Issue String) α :=
  (replayOrder seen stages (startWorking (startingBook b ns seen) seen)).map (fun last => observe last.finish)

theorem stageOrderRead_map [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (seen : Moment) (observe : Result Party → α) (project : α → β) (order : List (Stage Party)) :
    stageOrderRead b ns seen (fun r => project (observe r)) order =
      (stageOrderRead b ns seen observe order).map project := by
  unfold stageOrderRead
  cases replayOrder seen order (startWorking (startingBook b ns seen) seen) <;> rfl

private theorem posted_replays {base : Book String Party} {stamp : Moment} [DecidableEq Party] (seen : Moment)
    (xs : List (Stage Party)) (start last : Working base stamp)
    (posted : PostedInSequence seen xs start last) : replayOrder seen xs start = .ok last := by
  induction xs generalizing start with
  | nil => exact congrArg Except.ok posted
  | cons s xs ih =>
    obtain ⟨next,step,_,tail⟩ := posted
    simpa [replayOrder,step,bind,Except.bind] using ih next tail

theorem ReplayedInOrder.read [DecidableEq Party] {b : Book String Party} {ns : List (Notice Party)}
    {seen : Moment} {xs : List (Stage Party)} {out : Result Party}
    (posted : ReplayedInOrder b ns seen xs out) (observe : Result Party → α) :
    stageOrderRead b ns seen observe xs = .ok (observe out) := by
  obtain ⟨last,h,rfl⟩ := posted
  simp [stageOrderRead,posted_replays seen xs _ last h,Except.map]

/-- Аудит заданной последовательности этапов проводит их на исходной книге
без повторной сортировки и сравнивает результат с проверяемым журналом и книгой. -/
def stageOrderSatisfies [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (seen : Moment)
    (test : Result Party → Bool) (stages : List (Stage Party)) : Bool :=
  match replayOrder seen stages (startWorking (startingBook b ns seen) seen) with
  | .error _ => false
  | .ok last => test last.finish

def stageOrderMatches [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (seen : Moment)
    (out : Result Party) := stageOrderSatisfies b ns seen out.agreesOnPostings

def SameStageOutcome [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (seen : Moment)
    (out : Result Party) (stages : List (Stage Party)) : Prop :=
  ∃ last, replayOrder seen stages (startWorking (startingBook b ns seen) seen) = .ok last ∧
    (∀ f, (out.entries.filter f).length = (last.finish.entries.filter f).length) ∧
    (∀ f, (out.book.records.filter f).length = (last.finish.book.records.filter f).length)

theorem stageOrderMatches_iff [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party)) (seen : Moment)
    (out : Result Party) (stages : List (Stage Party)) :
    stageOrderMatches b ns seen out stages = true ↔ SameStageOutcome b ns seen out stages := by
  unfold stageOrderMatches stageOrderSatisfies SameStageOutcome
  cases replayOrder seen stages (startWorking (startingBook b ns seen) seen) with
  | error err => simp
  | ok last => simp [Result.agreesOnPostings,samePostings_iff]

/-- Успешный общий расчёт совпадает с последовательной проводкой всех
полученных этапов в хронологическом порядке, с сохранением их кратности. -/
theorem evaluate_replays [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (asOf : Moment) (out : Result Party) (run : evaluate b ns asOf = .ok out) :
    ∃ raw, noticeStages b ns asOf = .ok raw ∧ Chronological (byDecision raw) ∧
      (∀ select, ((byDecision raw).filter select).length = (raw.filter select).length) ∧
      ReplayedInOrder b ns asOf (byDecision raw) out := by
  let start := startWorking (startingBook b ns asOf) asOf
  cases plan : noticeStages b ns asOf with
  | error err =>
    unfold noticeStages at plan
    simp [evaluate,evaluateFor,evaluatePaired,plan,bind,Except.bind,Except.map] at run
  | ok raw =>
    refine ⟨raw,rfl,byDecision_ordered _,byDecision_count _,?_⟩
    unfold noticeStages at plan
    cases checked : runSchedule asOf (byDecision raw) start with
    | error err => simp [evaluate,evaluateFor,evaluatePaired,plan,← show start = _ from rfl,checked,bind,Except.bind,Except.map] at run
    | ok last =>
      have chain := runSchedule_replay _ _ _ _ (byDecision_ordered raw) checked
      refine ⟨last,chain,?_⟩
      simpa [evaluate,evaluateFor,evaluatePaired,plan,← show start = _ from rfl,checked,
        bind,Except.bind,Except.map] using run

/-- Расчёт по исходным обязанностям после отдельной проверки принадлежности
уступленной части и условий ст. 412. Адресат заявления остаётся фактическим. -/
def postAssigned [DecidableEq Party] (b : Book String Party) (n : Notice Party) (holder : Party) (asOf : Moment) :=
  evaluateFor b [n] (fun _ => holder) asOf

theorem postAssigned_replays [DecidableEq Party] (b : Book String Party) (n : Notice Party) (holder : Party)
    (asOf : Moment) (out : Result Party) (run : postAssigned b n holder asOf = .ok out) :
    ∃ raw, collectStages b [n] (fun _ => holder) asOf = .ok raw ∧ Chronological (byDecision raw) ∧
      (∀ select, ((byDecision raw).filter select).length = (raw.filter select).length) ∧
      ReplayedInOrder b [n] asOf (byDecision raw) out := by
  let start := startWorking (startingBook b [n] asOf) asOf
  cases plan : collectStages b [n] (fun _ => holder) asOf with
  | error err =>
    simp [postAssigned,evaluateFor,evaluatePaired,plan,bind,Except.bind,Except.map] at run
  | ok raw =>
    refine ⟨raw,rfl,byDecision_ordered _,byDecision_count _,?_⟩
    cases checked : runSchedule asOf (byDecision raw) start with
    | error err => simp [postAssigned,evaluateFor,evaluatePaired,plan,← show start = _ from rfl,checked,bind,Except.bind,Except.map] at run
    | ok last =>
      have chain := runSchedule_replay _ _ _ _ (byDecision_ordered raw) checked
      refine ⟨last,chain,?_⟩
      simpa [postAssigned,evaluateFor,evaluatePaired,plan,← show start = _ from rfl,checked,
        bind,Except.bind,Except.map] using run

private theorem concurrent_of_ties [DecidableEq Party] {base : Book String Party} {stamp : Moment}
    (s : Stage Party) (ts : List (Stage Party)) (out next : Working base stamp) (asOf : Moment)
    (ties : TiesAgree s ts out next asOf) : checkConcurrent s out next asOf ts = .ok () := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tail := ih (fun u m => ties u (.tail _ m))
    by_cases date : t.decision = s.decision
    · by_cases id : t.notice.id = s.notice.id
      · simp [checkConcurrent,date,id,tail,bind,Except.bind,pure,Except.pure]
      cases overlap : shared s t with
      | false => simp [checkConcurrent,date,overlap,tail,bind,Except.bind,pure,Except.pure]
      | true =>
        obtain ⟨ab,mid,ba,x,y,z,same⟩ := ties t (.head _) date id overlap
        have pair : checkPair s t out next asOf = .ok () := by
          simp [checkPair,x,y,z,same,bind,Except.bind,pure,Except.pure]
        simp [checkConcurrent,date,id,overlap,pair,tail,bind,Except.bind,pure,Except.pure]
    · simp [checkConcurrent,date,pure,Except.pure]

private theorem schedule_of_posted [DecidableEq Party] {base : Book String Party} {stamp : Moment}
    (asOf : Moment) (xs : List (Stage Party)) (start last : Working base stamp)
    (steps : PostedInSequence asOf xs start last) : runSchedule asOf xs start = .ok last := by
  induction xs generalizing start with
  | nil => exact congrArg Except.ok steps
  | cons s xs ih =>
    obtain ⟨next,h,ties,rest⟩ := steps
    simp [runSchedule,h,concurrent_of_ties _ _ _ _ _ ties,ih next rest,bind,Except.bind]

private theorem evaluateFor_of_steps [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (holder : Notice Party → Party) (asOf : Moment) (out : Result Party) (raw : List (Stage Party))
    (plan : collectStages b ns holder asOf = .ok raw)
    (steps : ReplayedInOrder b ns asOf (byDecision raw) out) : evaluateFor b ns holder asOf = .ok out := by
  obtain ⟨last,h,rfl⟩ := steps
  simp [evaluateFor,evaluatePaired,plan,bind,Except.bind,schedule_of_posted _ _ _ _ h,Except.map]

/-- Для успешного расчёта достаточно провести полученные этапы по порядку,
включая проверку совместимости совпадающих по времени заявлений. -/
theorem evaluate_iff_steps [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (asOf : Moment) (out : Result Party) :
    evaluate b ns asOf = .ok out ↔ ∃ raw, noticeStages b ns asOf = .ok raw ∧
      ReplayedInOrder b ns asOf (byDecision raw) out := by
  constructor
  · intro run
    obtain ⟨xs,h,_,_,steps⟩ := evaluate_replays b ns asOf out run
    exact ⟨xs,h,steps⟩
  · rintro ⟨xs,h,steps⟩
    exact evaluateFor_of_steps b ns (fun n => n.passive.target.creditor) asOf out xs h steps

theorem postAssigned_iff_steps [DecidableEq Party] (b : Book String Party) (n : Notice Party)
    (holder : Party) (asOf : Moment) (out : Result Party) :
    postAssigned b n holder asOf = .ok out ↔
      ∃ raw, collectStages b [n] (fun _ => holder) asOf = .ok raw ∧
        ReplayedInOrder b [n] asOf (byDecision raw) out := by
  constructor
  · intro run
    obtain ⟨xs,h,_,_,steps⟩ := postAssigned_replays b n holder asOf out run
    exact ⟨xs,h,steps⟩
  · rintro ⟨xs,h,steps⟩
    exact evaluateFor_of_steps b [n] (fun _ => holder) asOf out xs h steps

/-- Исходная часть книги после удаления прежних проводок пересчитываемых
заявлений. Все новые записи образуют пары в обратном порядке журнала. -/
def Result.PairedToSource [DecidableEq Party] (out : Result Party) (b : Book String Party)
    (ns : List (Notice Party)) : Prop :=
  PairedRecords (sourceBook b (ns.eraseDups.map (·.id))).records out.book.records out.entries.reverse

/-- Любая успешная обработка сохраняет дату осведомлённости, в том числе
при разбиении требований и повторной проводке. -/
theorem evaluate_dated [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (seen : Moment) (out : Result Party) (run : evaluate b ns seen = .ok out) :
    out.asOf = seen := by
  obtain ⟨_,_,_,_,last,_,rfl⟩ := evaluate_replays b ns seen out run
  exact last.dated

private theorem evaluateFor_paired [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (holder : Notice Party → Party) (seen : Moment) (out : Result Party)
    (run : evaluateFor b ns holder seen = .ok out) :
    out.PairedToSource b ns ∧ out.book = {b.throughDate seen with records := out.book.records} := by
  cases h : evaluatePaired b ns holder seen with
  | error e => simp [evaluateFor,h,Except.map] at run
  | ok certified =>
    simp [evaluateFor,h,Except.map] at run
    subst out
    exact ⟨by simpa [Result.PairedToSource,Working.finish] using certified.paired,certified.context⟩

theorem evaluate_paired [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (seen : Moment) (out : Result Party) (run : evaluate b ns seen = .ok out) :
    out.PairedToSource b ns := (evaluateFor_paired b ns _ seen out run).1

theorem evaluate_preserves_book [DecidableEq Party] (b : Book String Party) (ns : List (Notice Party))
    (seen : Moment) (out : Result Party) (run : evaluate b ns seen = .ok out) :
    out.book = {b.throughDate seen with records := out.book.records} :=
  (evaluateFor_paired b ns _ seen out run).2

theorem postAssigned_paired [DecidableEq Party] (b : Book String Party) (n : Notice Party) (holder : Party)
    (seen : Moment) (out : Result Party) (run : postAssigned b n holder seen = .ok out) :
    out.PairedToSource b [n] := (evaluateFor_paired b [n] _ seen out run).1

/-- В том числе при ином адресате сохраняются дата и все данные
исходной книги за исключением пересчитанных проводок. -/
theorem postAssigned_frame [DecidableEq Party] (b : Book String Party) (n : Notice Party)
    (holder : Party) (seen : Moment) (out : Result Party)
    (run : postAssigned b n holder seen = .ok out) :
    out.asOf = seen ∧ out.book = {b.throughDate seen with records := out.book.records} := by
  refine ⟨?_,(evaluateFor_paired b [n] (fun _ => holder) seen out run).2⟩
  cases h : evaluatePaired b [n] (fun _ => holder) seen with
  | error e => simp [postAssigned,evaluateFor,h,Except.map] at run
  | ok certified =>
    simp [postAssigned,evaluateFor,h,Except.map] at run
    subst out
    exact certified.dated

theorem withoutNotice [DecidableEq Party] (b : Book String Party) (asOf : Moment) :
    (evaluate b [] asOf).map Result.entries = .ok [] := by rfl

theorem withoutDelivery [DecidableEq Party] (b : Book String Party) (n : Notice Party) (asOf : Moment)
    (absent : n.delivered = none) :
    (evaluate b [n] asOf).map Result.entries = .ok [] := by
  simp [evaluate,evaluateFor,evaluatePaired,Working.finish,collectStages,runSchedule,startWorking,startingBook,Notice.stages,absent,byDecision,List.eraseDups,List.eraseDups.loop,
    bind,Except.bind,pure,Except.pure,Except.map,List.foldr,List.find?,List.filter,List.any,Option.any]

/-- Недопустимое одиночное заявление не создаёт записей зачёта, в том числе
после доставки адресату. -/
theorem barredNotice [DecidableEq Party] (b : Book String Party) (n : Notice Party) (asOf : Moment)
    (bar : n.permitted asOf = some false) :
    (evaluate b [n] asOf).map Result.entries = .ok [] := by
  unfold Notice.permitted at bar
  cases delivery : n.delivered with
  | none => exact withoutDelivery b n asOf delivery
  | some t =>
    cases time : asOf.before t <;>
      simp [evaluate,evaluateFor,evaluatePaired,Working.finish,collectStages,runSchedule,startWorking,startingBook,Notice.stages,delivery,time,bar,byDecision,List.eraseDups,
        List.eraseDups.loop,bind,Except.bind,pure,Except.pure,Except.map,List.foldr,
        List.find?,List.filter,List.any,Option.any] <;> rfl

/-- Приобретатель может отличаться от исходного кредитора. Истечение
давности активного требования запрещает проводку при любом адресате. -/
theorem barredAssigned [DecidableEq Party] (b : Book String Party) (n : Notice Party)
    (holder : Party) (asOf : Moment)
    (expired : n.active.limitationExpired.atTime asOf = some true) :
    (postAssigned b n holder asOf).map Result.entries = .ok [] := by
  have bar : n.permittedFor holder asOf = some false := by
    simp [Notice.permittedFor,expired,Delay.together]
  cases delivery : n.delivered with
  | none =>
    simp [postAssigned,evaluateFor,evaluatePaired,Working.finish,collectStages,runSchedule,startWorking,
      startingBook,Notice.stages,delivery,byDecision,List.eraseDups,List.eraseDups.loop,
      bind,Except.bind,pure,Except.pure,Except.map,List.foldr,List.find?,List.filter,List.any,Option.any]
  | some t =>
    cases time : asOf.before t <;>
      simp [postAssigned,evaluateFor,evaluatePaired,Working.finish,collectStages,runSchedule,startWorking,
        startingBook,Notice.stages,delivery,time,bar,byDecision,List.eraseDups,List.eraseDups.loop,
        bind,Except.bind,pure,Except.pure,Except.map,List.foldr,List.find?,List.filter,List.any,Option.any] <;> rfl

/-- При повторном расчёте исходная книга очищается от старых проводок по
каждому рассматриваемому заявлению, в том числе по отклонённому. -/
theorem barred_with_other [DecidableEq Party] (b : Book String Party) (n other : Notice Party)
    (seen : Moment) (bar : n.permitted seen = some false) (ids : n.id ≠ other.id) :
    evaluate b [n,other] seen = evaluate (sourceBook b [n.id]) [other] seen ∧
    evaluate b [other,n] seen = evaluate (sourceBook b [n.id]) [other] seen := by
  have diff : n ≠ other := fun eq => ids (congrArg Notice.id eq)
  have noStage (book : Book String Party) : n.stages book seen = .ok [] := by
    unfold Notice.permitted at bar
    cases stamp : n.delivered <;>
      simp [Notice.stages,stamp,bar,bind,Except.bind,pure,Except.pure]
  let clean := sourceBook (sourceBook b [n.id]) [other.id]
  have clear (forward : Bool) :
      sourceBook b (if forward then [n.id,other.id] else [other.id,n.id]) = clean := by
    dsimp only [clean,sourceBook]
    congr 1
    generalize b.records = rows
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      cases g : row.ground <;> try (simp [List.filter,g,ih])
      case setoff key =>
        cases forward <;> cases a : key == n.id <;> cases c : key == other.id <;>
          simp only [List.filter,List.contains,List.elem,g,a,c,Bool.not_false,Bool.not_true] at ih ⊢ <;> first | exact ih | exact congrArg (row :: ·) ih
  have ab := clear true
  have ba := clear false
  change sourceBook b [n.id,other.id] = clean at ab
  change sourceBook b [other.id,n.id] = clean at ba
  have neq {α : Type} {x y : α} [DecidableEq α] (d : x ≠ y) : (x == y) = false := by simpa using d
  have n1 := neq diff
  have n2 := neq (Ne.symm diff)
  have i1 := neq ids
  have i2 := neq (Ne.symm ids)
  have equiv (xs : List (Notice Party)) (b' : Book String Party) (ys : List (Notice Party))
      (hb : startingBook b xs seen = startingBook b' ys seen)
      (hs : collectStages b xs (fun n => n.passive.target.creditor) seen =
        collectStages b' ys (fun n => n.passive.target.creditor) seen) :
      evaluate b xs seen = evaluate b' ys seen := by
    unfold evaluate evaluateFor evaluatePaired
    rw [hb,hs]
  let arrived (x : Notice Party) := x.delivered.any (fun t => !seen.before t)
  have hidden (off : arrived other = false) : other.stages clean seen = .ok [] := by
    cases stamp : other.delivered with
    | none => simp [Notice.stages,stamp,pure,Except.pure]
    | some t =>
      cases future : seen.before t <;>
        simp [arrived,Option.any,stamp,future,Notice.stages,pure,Except.pure] at off ⊢
  have stageRead (xs : List (Notice Party)) (b' : Book String Party)
      (isClean : sourceBook b' (xs.eraseDups.map (·.id)) = clean)
      (shape : xs = [n,other] ∨ xs = [other,n] ∨ xs = [other]) :
      collectStages b' xs (fun x => x.passive.target.creditor) seen = other.stages clean seen := by
    dsimp only [collectStages]
    rw [isClean]
    cases h : arrived other with
    | false =>
      have empty := hidden h
      change other.delivered.any _ = false at h
      rcases shape with rfl | rfl | rfl <;> cases g : n.delivered.any (fun t => !seen.before t) <;>
        simp [List.eraseDups,List.eraseDups.loop,List.elem,List.find?,List.filter,List.any,
          n1,n2,i1,i2,h,g,empty,noStage,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure]
    | true =>
      change other.delivered.any _ = true at h
      rcases shape with rfl | rfl | rfl <;> cases result : other.stages clean seen <;>
        simp [List.eraseDups,List.eraseDups.loop,List.elem,List.find?,List.filter,List.any,
          n1,n2,i1,i2,h,noStage,result,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure]
  constructor <;> apply equiv <;>
    first | (solve | simp [startingBook,List.eraseDups,List.eraseDups.loop,List.elem,n1,n2,ab,ba,clean])
          | (apply Eq.trans (stageRead _ _ _ _) (Eq.symm (stageRead _ _ _ _)) <;>
             first | (solve | simp [List.eraseDups,List.eraseDups.loop,List.elem,n1,n2,ab,ba,clean])
                   | simp)

set_option linter.unusedVariables false in
theorem barred_with_delivered [DecidableEq Party] (b : Book String Party) (n other : Notice Party)
    (seen date : Moment) (bar : n.permitted seen = some false) (ids : n.id ≠ other.id)
    (arrived : other.delivered = some date) (visible : seen.before date = false) :
    evaluate b [n,other] seen = evaluate (sourceBook b [n.id]) [other] seen ∧
    evaluate b [other,n] seen = evaluate (sourceBook b [n.id]) [other] seen :=
  barred_with_other b n other seen bar ids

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
  let mut out : Working (original.throughDate asOf) asOf := ⟨⟨asOf,original.throughDate asOf,[]⟩,.initial,rfl,rfl⟩
  let some delivered := n.delivered | return out.toResult
  if asOf.before delivered || n.limit == some 0 then return out.toResult
  if !(n.active.subject matches .money _) || n.passive.target == second.target then throw (.history .scope)
  if let .only side := order then
    let chosen := match side with | .first => n | .second => {n with passive := second}
    return ← (evaluate original [chosen] asOf).mapError AllocationIssue.history
  let balance ← (original.remaining n.active.target delivered asOf n.active.extent).mapError AllocationIssue.history
  if balance == 0 then return out.toResult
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
  if total == 0 then return out.toResult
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
  return out.finish


/-- Пересчёт определяется книгой после снятия старых записей по всем
перечисленным идентификаторам. Сохраняется и точная ошибка расчёта. -/
theorem evaluate_clean [DecidableEq Party] (b c : Book String Party) (ns : List (Notice Party))
    (seen : Moment) (h : sourceBook b (ns.eraseDups.map (·.id)) =
      sourceBook c (ns.eraseDups.map (·.id))) :
    evaluate b ns seen = evaluate c ns seen := by
  have stages : noticeStages b ns seen = noticeStages c ns seen := by
    simp only [noticeStages,collectStages,h]
  unfold noticeStages at stages
  unfold evaluate evaluateFor evaluatePaired startingBook
  rw [stages,h]

end Obligations.Setoff
