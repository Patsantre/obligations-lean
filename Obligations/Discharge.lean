import Obligations.ForgivenessTerms
import Obligations.BankPayment

/-! Сарбаш, гл. 6, §§ 1–2, с. 310–315. Ключ указывает одну обязанность
внутри сделки. Эпизоды просрочки той же обязанности используют одни события
прекращения. Части нумеруются в единицах самого предмета исполнения. -/
namespace Obligations.Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
open Damages (Issue)
variable {Key Party Act : Type}

def Target.ofRef (r : Damages.Ref Key Party) : Target Key Party := ⟨r.contract,r.duty,r.debtor,r.creditor⟩

structure Duty (Key Party : Type) where
  case : Delay.Case Key Party
  divisible : Bool

def Duty.target (d : Duty Key Party) := Target.ofRef d.case.schedule.ref

def Duty.range (d : Duty Key Party) (extent : Extent) : Except (Issue Key) Portion :=
  let whole := d.case.whole
  let p := match extent with | .whole => whole | .part x => x
  if p.hi < p.lo || p.hi > whole.hi || (!d.divisible && p != whole) then .error .scope
  else .ok p

theorem indivisibleOnlyWhole (d : Duty Key Party) (indivisible : d.divisible = false)
    (extent : Extent) (p : Portion) (allowed : d.range extent = .ok p) : p = d.case.whole := by
  cases extent with
  | whole =>
    simp only [Duty.range] at allowed
    split at allowed <;> cases allowed
    rfl
  | part q =>
    by_cases eq : q = d.case.whole
    · subst q
      simp only [Duty.range] at allowed
      split at allowed <;> cases allowed
      rfl
    · simp [Duty.range,indivisible,eq] at allowed

inductive Source (Key : Type) where
  | code (provision : Key) | statute (provision : Key) | legalAct (provision : Key) | contract (clause : Key)
  deriving DecidableEq

inductive Ground (Key Party : Type) where
  /-- Действительное предоставление именно по этой обязанности. Принятие
  с отступлением означает принятие в счёт исполнения в установленной части. -/
  | performance (proper acceptedInDischarge : Evidence)
  | event (basis : Source Key) (applies : Evidence)
  /-- Парная запись в книге по проверенному заявлению о зачёте. -/
  | setoff (declaration : Key)
  | unilateral (basis : Source Key) (actor addressedTo : Party) (entitled effectivelyExercised : Evidence)
  deriving DecidableEq

structure Record (Key Party : Type) where
  target : Target Key Party
  id : Key
  when : Moment
  extent : Extent
  happened : Evidence
  ground : Ground Key Party
  deriving DecidableEq

def anyOf (xs : List (Option Bool)) : Option Bool :=
  if some true ∈ xs then some true else if none ∈ xs then none else some false

def finding (b : Option Bool) (asOf : Moment) : Evidence := b.elim .pending (fun v => .decided v asOf)

def Ground.applies [DecidableEq Party] (g : Ground Key Party) (d : Target Key Party) (asOf : Moment) : Option Bool :=
  match g with
  | .performance proper accepted => anyOf [proper.atTime asOf,accepted.atTime asOf]
  | .event _ applies => applies.atTime asOf
  | .setoff _ => some true
  | .unilateral source actor recipient entitled exercise =>
    let connected := (actor == d.creditor && recipient == d.debtor) || (actor == d.debtor && recipient == d.creditor)
    Delay.together [some (connected && !(source matches .legalAct _)),entitled.atTime asOf,exercise.atTime asOf]

/-- Использует установленное в гл. 2 основание права, доставку и срок
предупреждения. reference договора и стороны проверяются при применении. -/
def noticeRecord [DecidableEq Act] (a : UnilateralExercise.Agreement Party Act) (n : UnilateralExercise.Notice a)
    (terminatingAct : Act)
    (target : Target String Party) (id basis : String) (extent : Extent) (order := 0) :
    Option (Record String Party) := do
  if a.reference != target.contract || n.act != terminatingAct then none else
  let day ← a.effectiveDay n
  let origin ← a.origin n.act
  let source := if origin == .contract then Source.contract basis else .code basis
  let time : Moment := ⟨day,order⟩
  let yes := Evidence.decided true time
  return ⟨target,id,time,extent,yes,.unilateral source a.actor a.addressee yes yes⟩

/-- Перевод по верным реквизитам. Момент исполнения берётся из банковской
модели. Поручение без юридически значимого зачисления записи не создаёт. -/
def wireRecord [DecidableEq Bank] (wire : BankPayment.Wire Bank Place) (s : Sale Party Item)
    (contract duty id : Key) (offset amount order : Nat) (confirmed : Evidence) : Option (Record Key Party) := do
  let day ← wire.performanceDay
  return ⟨⟨contract,duty,s.buyer,s.seller⟩,id,⟨day,order⟩,.part ⟨offset,offset+amount⟩,
    confirmed,.performance confirmed confirmed⟩

inductive ProofKind where | receipt | endorsedOriginal | bank | carrier | registration deriving DecidableEq

/-- Документ подтверждает совершение конкретной операции. Дата самого
предоставления установлена из содержания; день выдачи документа может быть позже. -/
structure Proof (Key Party : Type) where
  target : Target Key Party
  operation : Key
  id : Key
  kind : ProofKind
  performance : Moment
  issued : Moment
  part : Portion
  /-- Подлинность, надлежащий источник и доказательственная сила для
  указанной части. Для надписи учтён возврат оригинала. -/
  authenticAndRelevant : Evidence
  deriving DecidableEq

structure Pact (Key Party : Type) where
  id : Key
  left : Party
  right : Party
  effective : Moment
  leftAssented : Evidence
  rightAssented : Evidence
  lawful : Evidence
  consistentWithNature : Evidence
  legs : List (Leg Key Party)
  /-- Проводка, рассчитанная по исходному документу из Book.releases. -/
  fromRelease : Bool := false
  deriving DecidableEq

def Pact.binding (p : Pact Key Party) (asOf : Moment) := Delay.together
  [p.leftAssented.atTime asOf,p.rightAssented.atTime asOf,p.lawful.atTime asOf,p.consistentWithNature.atTime asOf]

structure Book (Key Party : Type) where
  duties : List (Duty Key Party)
  records : List (Record Key Party) := []
  proofs : List (Proof Key Party) := []
  pacts : List (Pact Key Party) := []
  releases : List (Forgiveness.Document Party Key) := []

/-- Срез книги сохраняет для каждой обязанности проверенную границу истории. -/
def Book.throughDate (b : Book Key Party) (cut : Moment) : Book Key Party :=
  let cap := fun (d : Duty Key Party) =>
    let s := d.case.schedule
    {d with case := {d.case with schedule := {s with completeThrough := if cut.before s.completeThrough then cut else s.completeThrough}}}
  {b with duties := b.duties.map cap}

def Book.findDuty [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party) :
    Except (Issue Key) (Duty Key Party) := do
  let [d] := b.duties.filter (·.target == k) | throw .scope
  return d

def Pact.validate [DecidableEq Key] [DecidableEq Party] (p : Pact Key Party) (b : Book Key Party)
    (checkOpening := true) : Except (Issue Key) Unit := do
  if p.left == p.right || p.legs.isEmpty then throw .scope
  for leg in p.legs.eraseDups do
    let k := leg.target
    if !((k.debtor == p.left && k.creditor == p.right) || (k.creditor == p.left && k.debtor == p.right)) then throw .scope
    let d ← b.findDuty k
    if checkOpening && p.effective.before d.case.schedule.opens then throw .chronology
    if p.legs.any (fun other => other.target == k && other.entry.getD p.id == leg.entry.getD p.id && other != leg) then
      throw (.conflictingEntry (leg.entry.getD p.id))
    let _ ← d.range leg.extent

/-- Все записи, по которым на дату оценки уже получен ответ, сохраняются
при чтении последующих документов этой книги. -/
def HistoryFrom (source : Delay.Case Key Party) (asOf : Moment) :=
  {c : Delay.Case Key Party // (∀ e ∈ source.ends, (e.established.atTime asOf).isSome → e ∈ c.ends) ∧
    c = {source with ends := c.ends}}

private def HistoryFrom.withEnds {source : Delay.Case Key Party} {asOf : Moment}
    (state : HistoryFrom source asOf) (ends : List (Delay.EndOfPerformance Key Party))
    (keep : ∀ e ∈ state.val.ends, (e.established.atTime asOf).isSome → e ∈ ends) :
    HistoryFrom source asOf :=
  ⟨{state.val with ends},fun e mem known => keep e (state.property.1 e mem known) known,
    congrArg (fun c : Delay.Case Key Party => {c with ends}) state.property.2⟩

def insertEnd [DecidableEq Key] [DecidableEq Party] {prior : Delay.Case Key Party} {asOf : Moment}
    (state : HistoryFrom prior asOf)
    (id : Key) (when : Moment) (part : Portion) (reason : Delay.EndReason) (yes : Option Bool) :
    Except (Issue Key) (HistoryFrom prior asOf) := do
  let c := state.val
  let e := Delay.EndOfPerformance.mk c.schedule.ref id when part reason (finding yes asOf)
  if let some old := c.ends.find? (fun x => x.ref == e.ref && x.id == id) then
    if c.ends.any (fun x => x.ref == e.ref && x.id == id && x != old) then throw (.conflictingEntry id)
    if old.when != when || old.part != part || old.reason != reason then throw (.conflictingEntry id)
    if h : (old.established.atTime asOf).isSome then
      let previous := (old.established.atTime asOf).get h
      if yes.any (· != previous) then throw (.conflictingEntry id)
      return state
    else
      if yes.isNone then return state
      return state.withEnds (e :: c.ends.filter (· != old)) (by
        intro x mem known
        have different : x ≠ old := by intro eq; exact h (eq ▸ known)
        exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simp [different]⟩))
  if yes == some false then return state
  if when.before c.schedule.opens then throw .chronology
  return state.withEnds (e :: c.ends) (fun _ mem _ => List.mem_cons_of_mem _ mem)

/-- Установленное прекращение с указанными реквизитами имеется в истории.
Дата получения доказательства может быть более ранней, чем дата оценки. -/
def HasConfirmedEnd (c : Delay.Case Key Party) (asOf : Moment) (ref : Damages.Ref Key Party)
    (id : Key) (when : Moment) (part : Portion) (reason : Delay.EndReason) : Prop :=
  ∃ e ∈ c.ends, e.ref = ref ∧ e.id = id ∧ e.when = when ∧ e.part = part ∧
    e.reason = reason ∧ e.established.atTime asOf = some true

private theorem found_entry (p : α → Bool) (xs : List α) (x : α) (found : xs.find? p = some x) :
    x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases found
  | cons y ys ih =>
    cases h : p y <;> simp [List.find?_cons,h] at found
    · obtain ⟨mem,yes⟩ := ih found
      exact ⟨List.mem_cons_of_mem _ mem,yes⟩
    · subst x
      exact ⟨.head _,h⟩

theorem insertEnd_confirmed [DecidableEq Key] [DecidableEq Party]
    {prior : Delay.Case Key Party} {asOf : Moment} (s out : HistoryFrom prior asOf)
    (id : Key) (when : Moment) (part : Portion) (reason : Delay.EndReason)
    (run : insertEnd s id when part reason (some true) = .ok out) :
    HasConfirmedEnd out.val asOf s.val.schedule.ref id when part reason := by
  let e := Delay.EndOfPerformance.mk s.val.schedule.ref id when part reason (finding (some true) asOf)
  have fresh (ends : List (Delay.EndOfPerformance Key Party)) (h : out.val.ends = e :: ends) :
      HasConfirmedEnd out.val asOf s.val.schedule.ref id when part reason := by
    refine ⟨e,h ▸ List.Mem.head _,rfl,rfl,rfl,rfl,rfl,?_⟩
    simp [e,finding,Option.elim,Evidence.atTime,Moment.before]
  let key := fun (x : Delay.EndOfPerformance Key Party) => x.ref == s.val.schedule.ref && x.id == id
  cases lookup : s.val.ends.find? key with
  | none =>
    cases early : when.before s.val.schedule.opens <;>
      simp [insertEnd,← show key = _ from rfl,lookup,early,pure,Except.pure,bind,Except.bind,
        throw,MonadExceptOf.throw] at run
    subst out
    exact fresh _ rfl
  | some old =>
    obtain ⟨mem,hit⟩ := found_entry key _ _ lookup
    simp [key] at hit
    dsimp [key] at lookup
    cases conflict : s.val.ends.any (fun x => x.ref == s.val.schedule.ref && x.id == id && x != old) <;>
      cases shape : (old.when != when || old.part != part || old.reason != reason) <;>
      cases known : old.established.atTime asOf with
      | none =>
        simp [insertEnd, key,lookup,conflict,shape,known,pure,Except.pure,bind,Except.bind,
          throw,MonadExceptOf.throw] at run
        all_goals first | contradiction | subst out; exact fresh _ rfl
      | some v =>
        cases v <;> simp [insertEnd,key,lookup,conflict,shape,known,pure,Except.pure,bind,Except.bind,
          Option.any,throw,MonadExceptOf.throw] at run
        all_goals first | contradiction | {
          subst out
          simp at shape
          exact ⟨old,mem,hit.1,hit.2,shape.1.1,shape.1.2,shape.2,known⟩ }

def HistoryFrom.start (c : Delay.Case Key Party) (asOf : Moment) : HistoryFrom c asOf :=
  ⟨c,fun _ mem _ => mem,rfl⟩

def HistoryFrom.compose {source : Delay.Case Key Party} {asOf : Moment}
    (first : HistoryFrom source asOf) (next : HistoryFrom first.val asOf) : HistoryFrom source asOf :=
  ⟨next.val,fun e mem known => next.property.1 e (first.property.1 e mem known) known,
    next.property.2.trans (congrArg (fun c : Delay.Case Key Party => {c with ends := next.val.ends}) first.property.2)⟩

private theorem HasConfirmedEnd.persist {c : Delay.Case Key Party} {asOf ref id when part reason}
    (fact : HasConfirmedEnd c asOf ref id when part reason) (next : HistoryFrom c asOf) :
    HasConfirmedEnd next.val asOf ref id when part reason := by
  obtain ⟨e,mem,identity,code,date,scope,cause,yes⟩ := fact
  exact ⟨e,next.property.1 e mem (by simp [yes]),identity,code,date,scope,cause,yes⟩

def Record.confirmedIn [DecidableEq Party] (x : Record Key Party) (d : Duty Key Party)
    (k : Target Key Party) (asOf : Moment) (c : Delay.Case Key Party) : Prop :=
  ∃ part, d.range x.extent = .ok part ∧ (
    Delay.together [x.ground.applies k asOf,x.happened.atTime asOf] = some true →
    HasConfirmedEnd c asOf d.case.schedule.ref x.id x.when part
      (if x.ground matches .performance .. then .performance else .otherDischarge))

private theorem Record.confirmedIn_persist [DecidableEq Party] {x : Record Key Party} {d k asOf c}
    (fact : x.confirmedIn d k asOf c) (next : HistoryFrom c asOf) : x.confirmedIn d k asOf next.val := by
  obtain ⟨part,range,applied⟩ := fact
  exact ⟨part,range,fun yes => (applied yes).persist next⟩

def Duty.readRow [DecidableEq Key] [DecidableEq Party] (d : Duty Key Party)
    (b : Book Key Party) (k : Target Key Party) (asOf : Moment) (rows : List (Record Key Party))
    (x : Record Key Party) (source : Delay.Case Key Party) (same : source.schedule.ref = d.case.schedule.ref) :
    Except (Issue Key) {out : HistoryFrom source asOf // x.confirmedIn d k asOf out.val} := do
  if rows.any (fun y => y.id == x.id && x != y) then throw (.conflictingEntry x.id)
  let part ← match h : d.range x.extent with
    | .error e => throw e
    | .ok p => pure (⟨p,h⟩ : {q // d.range x.extent = .ok q})
  have rangeRead := part.property
  let part := part.val
  let applies := x.ground.applies k asOf
  let isPerf := x.ground matches .performance ..
  let reason := if isPerf then Delay.EndReason.performance else .otherDischarge
  let happened := x.happened.atTime asOf
  -- Платёж из графика и подтверждающая его расписка учитываются один раз.
  if isPerf && happened != some false && source.schedule.paid.any (fun row => row.when == x.when && row.amount > 0) then
    throw (.conflictingEntry x.id)
  let start := HistoryFrom.start source asOf
  let first ← match h : insertEnd start x.id x.when part reason (Delay.together [applies,happened]) with
    | .error e => throw e
    | .ok s => pure (⟨s,fun yes => by
        rw [yes] at h
        exact same ▸ insertEnd_confirmed start s x.id x.when part reason h⟩ :
        {s : HistoryFrom source asOf // Delay.together [applies,happened] = some true →
          HasConfirmedEnd s.val asOf d.case.schedule.ref x.id x.when part reason})
  let mut c := HistoryFrom.start first.val.val asOf
  if isPerf then
    let proofs := b.proofs.filter (fun p => p.target == k && !asOf.before p.issued)
    for p in proofs.eraseDups do
      if p.operation != x.id then continue
      if proofs.any (fun q => q.id == p.id && q != p) then throw (.conflictingEntry p.id)
      if p.performance != x.when || p.issued.before p.performance then throw .chronology
      if p.part.lo < part.lo || part.hi < p.part.hi || p.part.hi < p.part.lo then throw .scope
      let known := p.authenticAndRelevant.atTime asOf
      -- Непроверенный документ не опровергает самостоятельное доказательство.
      if known != some true then continue
      let acknowledges := p.kind == .receipt || p.kind == .endorsedOriginal
      if x.happened.atTime asOf == some false then throw (.conflictingEntry p.id)
      if acknowledges then
        if let .performance _ accepted := x.ground then
          if accepted.atTime asOf == some false then throw (.conflictingEntry p.id)
      c ← insertEnd c p.id x.when p.part reason (if acknowledges then some true else applies)
  return ⟨first.val.compose c,part,rangeRead,fun yes => (first.property yes).persist c⟩

def Duty.readRows [DecidableEq Key] [DecidableEq Party] (d : Duty Key Party)
    (b : Book Key Party) (k : Target Key Party) (asOf : Moment) (rows selected : List (Record Key Party)) :
    (todo : List (Record Key Party)) → (s : HistoryFrom d.case asOf) →
    (∀ x ∈ selected, x ∈ todo ∨ x.confirmedIn d k asOf s.val) →
    Except (Issue Key) {out : HistoryFrom d.case asOf // ∀ x ∈ selected, x.confirmedIn d k asOf out.val}
  | [],s,all => .ok ⟨s,fun x mem => by simpa using all x mem⟩
  | x :: xs,s,all => do
    have same := congrArg (fun c : Delay.Case Key Party => c.schedule.ref) s.property.2
    let item ← d.readRow b k asOf rows x s.val same
    d.readRows b k asOf rows selected xs (s.compose item.val) (by
      intro y mem
      rcases all y mem with unprocessed | recorded
      · rcases List.mem_cons.mp unprocessed with rfl | rest
        · exact .inr item.property
        · exact .inl rest
      · exact .inr (Record.confirmedIn_persist recorded item.val))

/-- Результат содержит тот же график, прежнюю историю платежей и интервалы
просрочки. Новые записи указывают только на затронутую обязанность. -/
def Duty.readRecordedHistory [DecidableEq Key] [DecidableEq Party] (d : Duty Key Party)
    (b : Book Key Party) (k : Target Key Party) (cut asOf : Moment) :
    Except (Issue Key) {out : HistoryFrom {d.case with schedule := {d.case.schedule with completeThrough := cut}} asOf //
      ∀ x ∈ (b.records.filter (fun row => row.target == k && !cut.before row.when)).eraseDups,
        x.confirmedIn d k asOf out.val} := do
  if asOf.before cut then throw .chronology
  if d.case.schedule.completeThrough.before cut then throw .incomplete
  let rows := b.records.filter (fun x => x.target == k && !cut.before x.when)
  let selected := rows.eraseDups
  let posted ← d.readRows b k asOf rows selected selected (HistoryFrom.start d.case asOf) (fun _ mem => .inl mem)
  let mut c := HistoryFrom.start posted.val.val asOf
  let pacts := b.pacts.filter (fun p => !cut.before p.effective)
  for p in pacts.eraseDups do
    let legs := p.legs.eraseDups.filter (·.target == k)
    if legs.isEmpty then continue
    if pacts.any (fun q => q.id == p.id && p != q) then throw (.conflictingEntry p.id)
    let binding := p.binding asOf
    if binding == some false then continue
    p.validate b
    for leg in legs do
      c ← insertEnd c (leg.entry.getD p.id) p.effective (← d.range leg.extent) .otherDischarge binding
  let history := posted.val.compose c
  let out : HistoryFrom {d.case with schedule := {d.case.schedule with completeThrough := cut}} asOf :=
    ⟨{history.val with schedule := {history.val.schedule with completeThrough := cut}},history.property.1,
      congrArg (fun v : Delay.Case Key Party => {v with schedule := {v.schedule with completeThrough := cut}})
        history.property.2⟩
  return ⟨out,fun x mem => by
    obtain ⟨part,range,applied⟩ := posted.property x mem
    exact ⟨part,range,fun yes => (applied yes).persist c⟩⟩

def Duty.readHistory [DecidableEq Key] [DecidableEq Party] (d : Duty Key Party) (b : Book Key Party)
    (k : Target Key Party) (cut asOf : Moment) :=
  (d.readRecordedHistory b k cut asOf).map Subtype.val

def Book.history [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Delay.Case Key Party) := do
  let d ← b.findDuty k
  (d.readHistory b k cut asOf).map Subtype.val

theorem Book.history_preserves_facts [DecidableEq Key] [DecidableEq Party] (b : Book Key Party)
    (k : Target Key Party) (d : Duty Key Party) (cut asOf : Moment) (out : Delay.Case Key Party)
    (found : b.findDuty k = .ok d) (read : b.history k cut asOf = .ok out) :
    (∀ e ∈ d.case.ends, (e.established.atTime asOf).isSome → e ∈ out.ends) ∧
    out = {d.case with ends := out.ends,schedule := {d.case.schedule with completeThrough := cut}} := by
  cases h : d.readHistory b k cut asOf with
  | error err => simp [Book.history,found,h,bind,Except.bind,Except.map] at read
  | ok c =>
    simp [Book.history,found,h,bind,Except.bind,Except.map] at read
    subst out
    exact c.property

private theorem survives_dedup [BEq α] [LawfulBEq α] (x : α) (xs : List α) (mem : x ∈ xs) :
    x ∈ xs.eraseDups := by
  have reverseMem (ys : List α) (h : x ∈ ys) : x ∈ ys.reverse := by
    induction ys with
    | nil => cases h
    | cons y ys ih =>
      rw [List.reverse_cons]
      rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_append_of_mem_right _ (.head _)
      · exact List.mem_append_of_mem_left _ (ih tail)
  have loop (rest acc : List α) (h : x ∈ rest ∨ x ∈ acc) : x ∈ List.eraseDups.loop rest acc := by
    induction rest generalizing acc with
    | nil => exact reverseMem acc (by simpa using h)
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen]
      · apply ih
        simp only [List.mem_cons] at *
        rcases h with (hy | tail) | prior
        · exact .inr (.inl hy)
        · exact .inl tail
        · exact .inr (.inr prior)
      · apply ih
        rcases h with front | back
        · rcases List.mem_cons.mp front with rfl | tail
          · exact .inr (List.mem_of_elem_eq_true seen)
          · exact .inl tail
        · exact .inr back
  exact loop xs [] (.inl mem)

/-- Каждая применимая и подтверждённая проводка до даты среза
представлена в успешно прочитанной истории своего требования. -/
theorem Book.history_records_confirmed [DecidableEq Key] [DecidableEq Party] (b : Book Key Party)
    (k : Target Key Party) (d : Duty Key Party) (cut asOf : Moment) (out : Delay.Case Key Party)
    (found : b.findDuty k = .ok d) (read : b.history k cut asOf = .ok out)
    (x : Record Key Party) (mem : x ∈ b.records) (target : x.target = k) (reached : cut.before x.when = false) :
    x.confirmedIn d k asOf out := by
  cases h : d.readRecordedHistory b k cut asOf with
  | error err => simp [Book.history,Duty.readHistory,found,h,bind,Except.bind,Except.map] at read
  | ok certified =>
    simp [Book.history,Duty.readHistory,found,h,bind,Except.bind,Except.map] at read
    subst out
    exact certified.property x (survives_dedup _ _ (List.mem_filter.mpr ⟨mem,by simp [target,reached]⟩))

def Book.remaining [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (k : Target Key Party)
    (cut asOf : Moment) (extent := Extent.whole) := do
  let d ← b.findDuty k
  let c ← b.history k cut asOf
  let p ← c.position (← d.range extent) cut asOf
  return p.outstanding

/-- Сколько единиц в указанной части обязательства действительно исполнено
по каждому моменту. Уже прекращённые единицы не включаются. При совпадении
отметок времени проверяем, зависит ли вклад платежа от порядка оснований. -/
def Book.performanceCredits [DecidableEq Key] [DecidableEq Party] (b : Book Key Party)
    (k : Target Key Party) (extent : Extent) (cut asOf : Moment) : Except (Issue Key) (List Delay.Entry) := do
  let d ← b.findDuty k
  let p ← d.range extent
  let h ← b.history k cut asOf
  let s := h.schedule
  let ends := h.ends.filter (·.ref == s.ref)
  let events := ends.filter (·.reason == Delay.EndReason.performance)
  let times := (s.paid.map (·.when) ++ events.map (·.when)).eraseDups
  let mut out := []
  for time in times do
    if cut.before time then continue
    if time.before s.opens then throw .chronology
    let before ← if time == s.opens then pure (p.hi-p.lo) else
      (h.position p time asOf .beforeEvent).map (·.outstanding)
    let after := (← h.position p time asOf).outstanding
    let mut credit := before-after
    if ends.any (fun e => e.when == time && e.reason != Delay.EndReason.performance) ||
        h.interruptions.any (fun w => w.starts == time || w.resumes == some time) then
      let priorWindows := (h.interruptions.filter (·.starts != time)).map (fun w =>
        if w.resumes == some time then {w with resumes := none} else w)
      let cashOnly := {h with interruptions := priorWindows, ends := h.ends.filter (fun e =>
        e.when != time || e.reason == Delay.EndReason.performance)}
      let othersOnly := {h with
        schedule := {s with paid := s.paid.filter (·.when != time)},
        ends := h.ends.filter (fun e => e.when != time || e.reason != Delay.EndReason.performance)}
      credit := before - (← cashOnly.position p time asOf).outstanding
      if credit != (← othersOnly.position p time asOf).outstanding - after then throw .chronology
    if credit > 0 then out := ⟨time,credit⟩ :: out
  return out

/-- Отдельная обязанность, которую стороны прямо предусмотрели как последствие
соглашения. Её предмет, адресаты и момент возникновения заданы условиями. -/
structure Consequence (Key Party Act : Type) where
  pact : Key
  arises : Moment
  permissible : Evidence
  conditionMet : Evidence
  duty : Obligation Party Act

def Book.consequence [DecidableEq Key] [DecidableEq Party] (b : Book Key Party) (e : Consequence Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Option (Obligation Party Act)) := do
  if asOf.before cut then throw .chronology
  if cut.before e.arises then return none
  let [p] := (b.pacts.filter (·.id == e.pact)).eraseDups | throw .scope
  if cut.before p.effective then return none
  if e.arises.before p.effective then throw .chronology
  if !((e.duty.debtor == p.left && e.duty.creditor == p.right) ||
      (e.duty.debtor == p.right && e.duty.creditor == p.left)) then throw .scope
  let result := Delay.together [p.binding asOf,e.permissible.atTime asOf,e.conditionMet.atTime asOf]
  if result == some false then return none
  p.validate b
  let some _ := result | throw (.factNeeded p.id)
  return some e.duty

end Obligations.Discharge

namespace Obligations.Discharge
open Surety (Moment)
open Subsidiary (Portion)
open Damages (Issue)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

private theorem insertEnd_origin {prior : Delay.Case Key Party} {asOf : Moment}
    (s out : HistoryFrom prior asOf) (id : Key) (when : Moment) (part : Portion)
    (reason : Delay.EndReason) (yes : Option Bool)
    (run : insertEnd s id when part reason yes = .ok out)
    (e : Delay.EndOfPerformance Key Party) (mem : e ∈ out.val.ends) :
    e ∈ s.val.ends ∨ (e.id = id ∧ e.when = when ∧ e.part = part ∧ e.reason = reason) := by
  simp only [insertEnd,pure,Except.pure,bind,Except.bind,throw,MonadExceptOf.throw] at run
  repeat' first | split at run | contradiction | cases run
  all_goals first | exact .inl mem | skip
  all_goals
    rcases List.mem_cons.mp mem with rfl | m
    · exact .inr ⟨rfl,rfl,rfl,rfl⟩
    first | exact .inl m | exact .inl (List.mem_filter.mp m).1

private theorem read_bind {α β : Type} (x : Except (Issue Key) α) (f : α → Except (Issue Key) β) (y : β) :
    (x >>= f) = .ok y ↔ ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp [bind,Except.bind]

private theorem row_origin (d : Duty Key Party) (b : Book Key Party) (k : Target Key Party)
    (seen : Moment) (rows : List (Record Key Party)) (x : Record Key Party) (c : Delay.Case Key Party)
    (same : c.schedule.ref = d.case.schedule.ref) (out) (run : d.readRow b k seen rows x c same = .ok out)
    (id : Key) (setoff : x.ground = .setoff id) (e : Delay.EndOfPerformance Key Party)
    (mem : e ∈ out.val.val.ends) :
    e ∈ c.ends ∨ (e.id = x.id ∧ e.when = x.when ∧ d.range x.extent = .ok e.part ∧ e.reason = .otherDischarge) := by
  have fail {α β : Type} (err : Issue Key) (f : α → Except (Issue Key) β) :
      (throw err >>= f) = .error err := rfl
  have pureStep {α β : Type} (z : α) (f : α → Except (Issue Key) β) :
      (pure z >>= f) = f z := rfl
  by_cases conflict : rows.any (fun y => y.id == x.id && x != y) = true
  · simp only [Duty.readRow,conflict,if_true,fail] at run
  simp only [Duty.readRow,if_neg conflict,setoff,Bool.false_and,Bool.false_eq_true,if_false,fail,pureStep] at run
  split at run
  · contradiction
  rename_i p range
  split at run
  · contradiction
  rename_i v eq
  cases run
  rcases insertEnd_origin _ _ _ _ _ _ _ eq e mem with old | ⟨r,t,h,w⟩
  · exact .inl old
  exact .inr ⟨r,t,by rw [h]; exact range,by simpa [setoff] using w⟩

private theorem rows_origin (d : Duty Key Party) (b : Book Key Party) (k : Target Key Party)
    (seen : Moment) (rows selected todo : List (Record Key Party)) (s : HistoryFrom d.case seen)
    (all) (out) (run : d.readRows b k seen rows selected todo s all = .ok out)
    (onlySetoff : ∀ x ∈ todo, ∃ id, x.ground = .setoff id)
    (e : Delay.EndOfPerformance Key Party) (mem : e ∈ out.val.val.ends) :
    e ∈ s.val.ends ∨ ∃ x ∈ todo, e.id = x.id ∧ e.when = x.when ∧
      d.range x.extent = .ok e.part ∧ e.reason = .otherDischarge := by
  induction todo generalizing s with
  | nil => rw [Duty.readRows] at run; cases run; exact .inl mem
  | cons x xs ih =>
    rw [Duty.readRows] at run
    obtain ⟨step,h,rest⟩ := (read_bind ..).mp run
    rcases ih _ _ rest (fun y m => onlySetoff y (.tail _ m)) with prior | ⟨y,m,eq⟩
    · obtain ⟨id,ground⟩ := onlySetoff x (.head _)
      rcases row_origin _ _ _ _ _ _ _ _ _ h id ground e prior with old | eq
      · exact .inl old
      exact .inr ⟨x,.head _,eq⟩
    exact .inr ⟨y,.tail _ m,eq⟩

private theorem skipped_loop {α β ε : Type} (f : α → β → Except ε (ForInStep β))
    (xs : List α) (s : β) (skip : ∀ x ∈ xs, f x s = .ok (.yield s)) :
    List.forIn.loop f xs s = .ok s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn.loop,skip x (.head _)]
    exact ih (fun y m => skip y (.tail _ m))

theorem Book.setoff_origin (b : Book Key Party) (k : Target Key Party) (cut seen : Moment)
    (d : Duty Key Party) (c : Delay.Case Key Party)
    (found : b.findDuty k = .ok d) (read : b.history k cut seen = .ok c)
    (onlySetoff : ∀ x ∈ (b.records.filter (fun row => row.target == k && !cut.before row.when)).eraseDups,
      ∃ id, x.ground = .setoff id)
    (legs : ∀ p ∈ (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups,
      p.legs.eraseDups.filter (·.target == k) = [])
    (e : Delay.EndOfPerformance Key Party) (mem : e ∈ c.ends) :
    e ∈ d.case.ends ∨
      ∃ x ∈ (b.records.filter (fun row => row.target == k && !cut.before row.when)).eraseDups,
        e.id = x.id ∧ e.when = x.when ∧ d.range x.extent = .ok e.part ∧ e.reason = .otherDischarge := by
  have fail {α β : Type} (err : Issue Key) (f : α → Except (Issue Key) β) :
      (throw err >>= f) = .error err := rfl
  have pureStep {α β : Type} (z : α) (f : α → Except (Issue Key) β) :
      (pure z >>= f) = f z := rfl
  have okStep {α β : Type} (z : α) (f : α → Except (Issue Key) β) :
      (Except.ok z >>= f) = f z := rfl
  simp only [Book.history,found,okStep,Duty.readHistory,Duty.readRecordedHistory,ForIn.forIn,List.forIn] at read
  cases h : seen.before cut <;> cases g : d.case.schedule.completeThrough.before cut <;>
    simp only [h,g,if_true,Bool.false_eq_true,if_false,fail,pureStep] at read
  all_goals first | contradiction | skip
  simp (disch := intro p m; simp only [legs p m,List.isEmpty,if_true,pure,Except.pure]) only
    [skipped_loop (xs := (b.pacts.filter (fun p => !cut.before p.effective)).eraseDups),okStep] at read
  generalize eq : Duty.readRows d b k seen _ _ _ _ _ = v at read
  cases v with
  | error => contradiction
  | ok s =>
    have same : {s.val.val with schedule := {s.val.val.schedule with completeThrough := cut}} = c :=
      Except.ok.inj read
    rw [← same] at mem
    exact rows_origin _ _ _ _ _ _ _ _ _ _ eq onlySetoff e mem

end Obligations.Discharge
