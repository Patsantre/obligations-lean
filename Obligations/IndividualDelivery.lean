import Obligations.PerformanceAfterLiability
import Obligations.PerformanceAtDebtorExpense

/-! Сарбаш, гл. 5, § 7, с. 277–279. Отобрание индивидуальной вещи и
конкуренция несовместимых обязательственных требований к одному должнику. -/
namespace Obligations.Damages.IndividualDelivery
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open PerformanceAfterLiability (Matter)
variable {Key Party Act : Type}

inductive Right where | real (title : AtDebtorExpense.Title) | paidUse deriving DecidableEq
inductive Temporary where | lease | gratuitousUse | custody deriving DecidableEq

inductive Holding (Key Party : Type) where
  | debtor | absent
  | temporary (holder : Party) (basis : Temporary)
  /-- Установлены и передача вещи, и возникновение вещного права, включая
  требуемую регистрацию. fulfilled указывает конкретное зачтённое исполнение. -/
  | conveyed (holder : Party) (right : AtDebtorExpense.Title) (fulfilled : Option (Ref Key Party))
  deriving DecidableEq

structure Change (Key Party : Type) where
  thing : Key
  debtor : Party
  atTime : Moment
  known : Moment
  state : Holding Key Party
  deriving DecidableEq

inductive Origin where
  | exact (date known : Moment)
  /-- Суд установил интервал возникновения обязательства и невозможность
  более точного датирования. -/
  | interval (earliest latest known : Moment)
  | awaitingEvidence
  deriving DecidableEq

inductive FilingKind where | delivery | damages | demandLetter deriving DecidableEq
structure Filing (Key Party : Type) where
  ref : Ref Key Party
  byParty : Party
  against : Party
  kind : FilingKind
  filed : Moment
  counts : Evidence

structure Election (Party : Type) where
  byParty : Party
  effective : Moment
  /-- В данной позиции действителен выбор убытков взамен передачи. -/
  established : Evidence

structure Claim (Key Party Act : Type) where
  thing : Key
  right : Right
  matter : Matter Key Party Act
  arose : Origin
  /-- Установлены индивидуализация вещи и применимость ст. 398 к этому притязанию. -/
  applicable : Evidence
  /-- При занятой третьим лицом вещи для иных требований, кроме приобретения
  собственности, совместимость устанавливается в конкретном деле. -/
  compatibleWithOccupancy : Evidence := .pending
  /-- Судьба первоначального притязания после подтверждённой передачи
  третьему лицу и позднейшего возврата вещи в сферу должника. -/
  afterReturn : Evidence := .pending
  damagesInstead : Option (Election Party) := none
  /-- Статьи, покрывающие стоимость самого неполученного исполнения. -/
  substituteHeads : List Key := []
  substitutePayments : List Key := []

structure Roster (Key Party Act : Type) where
  thing : Key
  debtor : Party
  completeThrough : Moment
  initial : Holding Key Party
  changes : List (Change Key Party) := []
  /-- Одновременно заявляемые, взаимно исключающие требования на эту вещь. -/
  claims : List (Claim Key Party Act)
  filings : List (Filing Key Party) := []

inductive Issue (Key : Type) where
  | scope | chronology | incomplete | conflictingPossession
  | proof (id : Key) | prior (why : PerformanceAfterLiability.Issue Key) | damages (why : Damages.Issue Key)
  deriving DecidableEq

inductive Outcome (Party : Type) where
  | preferred (joinHolder : Option Party)
  | anotherCreditor | priorityOpen | notApplicable | notOutstanding | released | alreadyDelivered
  | damagesChosen | unavailable | propertyPassed
  deriving DecidableEq

private def earlier (a b : Moment) := if a.before b then a else b
private def later (a b : Moment) := if a.before b then b else a

private def Roster.holding [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (cut asOf : Moment) : Except (Issue Key) (Holding Key Party) := do
  let xs := r.changes.filter (fun x => x.thing == r.thing && x.debtor == r.debtor && !cut.before x.atTime)
  let some first := xs.head? | return r.initial
  let latest := xs.foldl (fun s x => later s x.atTime) first.atTime
  let states := xs.filter (·.atTime == latest)
  if states.any (fun x => x.known.before x.atTime) then throw .chronology
  if states.any (fun x => asOf.before x.known) then throw (.proof r.thing)
  let [s] := (states.map Change.state).eraseDups | throw .conflictingPossession
  return s

/-- Юридически состоявшаяся передача по прежнему обязательству сохраняется
в истории и при последующем изменении места нахождения вещи. -/
private def Roster.conveyance [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) (right : Right) (origin : Origin) (cut asOf : Moment) (onlyFulfilled := false) :
    Except (Issue Key) (Option (Outcome Party)) := do
  let changes := r.changes.filter (fun x => x.thing == r.thing && x.debtor == r.debtor && !cut.before x.atTime)
  let lower := match origin with
    | .exact date known | .interval date _ known => if asOf.before known then none else some date
    | .awaitingEvidence => none
  let mut states := [r.initial]
  for x in changes do
    if let .conveyed _ _ fulfilled := x.state then
      if onlyFulfilled && fulfilled != some ref then continue
      if lower.any (fun lo => x.atTime.before lo) then
        if fulfilled == some ref then throw .chronology
        continue
      if x.known.before x.atTime then throw .chronology
      if asOf.before x.known then throw (.proof r.thing)
      if changes.any (fun y => y.atTime == x.atTime && y.state != x.state) then throw .conflictingPossession
      states := x.state :: states
  let mut passed := false
  let mut delivered := false
  for state in states do
    if let .conveyed who title fulfilled := state then
      if who == r.debtor then throw .scope
      passed := true
      if let some named := fulfilled then
        if named.debtor != r.debtor || named.creditor != who then throw .scope
        if named == ref then
          if right != .real title then throw .scope
          delivered := true
  return if delivered then some .alreadyDelivered else if passed then some .propertyPassed else none

private def Claim.wantsMoney [DecidableEq Party] (c : Claim Key Party Act) (cut asOf : Moment) :
    Except (Issue Key) Bool := do
  let some e := c.damagesInstead | return false
  let r := c.matter.file.ref
  if e.byParty != r.creditor || cut.before e.effective then return false
  if e.effective.before r.occurred then throw .chronology
  if let .decided true known := e.established then
    if known.before e.effective then throw .chronology
  (e.established.atTime asOf).elim (.error (.proof r.duty)) pure

def Claim.obstacle [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (c : Claim Key Party Act) (give : Right → Key → Option Act) (cut asOf : Moment) : Except (Issue Key) (Option (Outcome Party)) := do
  let m := c.matter
  let ref := m.file.ref
  let p := m.performance.obligation
  let some act := give c.right c.thing | throw .scope
  if c.matter.principalDuty != ref.duty || p.duty.debtor != ref.debtor || p.duty.creditor != ref.creditor ||
      p.duty.content != .perform act then throw .scope
  if cut.before ref.occurred || cut.day < p.dueDay then return some .notOutstanding
  if let .fulfilled event := p.history then
    if event.day ≤ cut.day then return some .alreadyDelivered
  let some applies := c.applicable.atTime asOf | throw (.proof ref.duty)
  if !applies then return some .notApplicable
  if ← c.wantsMoney cut asOf then return some .damagesChosen
  let current := {m with performance := {m.performance with asOf := cut.day}}
  let s ← (current.status cut asOf).mapError Issue.prior
  if s != .retained then return some .released
  return none

private structure Bounds where
  low : Moment
  high : Moment
  final : Bool

private def Claim.bounds (c : Claim Key Party Act) (asOf : Moment) : Except (Issue Key) Bounds := do
  let breach := c.matter.file.ref.occurred
  let pending : Bounds := ⟨⟨0,0⟩,breach,false⟩
  match c.arose with
  | .awaitingEvidence => return pending
  | .exact date known =>
    if known.before date || breach.before date then throw .chronology
    return if asOf.before known then pending else ⟨date,date,true⟩
  | .interval lo hi known =>
    if hi.before lo || known.before hi || breach.before hi then throw .chronology
    return if asOf.before known then pending else ⟨lo,hi,true⟩

/-- Доказанные границы даты возникновения на момент осведомлённости.
Для точной даты обе границы совпадают. -/
def Origin.confirmed (origin : Origin) (breach seen low high : Moment) : Prop :=
  match origin with
  | .awaitingEvidence => False
  | .exact date known => low = date ∧ high = date ∧ known.before date = false ∧
      breach.before date = false ∧ seen.before known = false
  | .interval first last known => low = first ∧ high = last ∧ last.before first = false ∧
      known.before last = false ∧ breach.before last = false ∧ seen.before known = false

theorem Origin.confirmed_later (origin : Origin) (breach seen later low high : Moment)
    (confirmed : origin.confirmed breach seen low high) (order : later.before seen = false) :
    origin.confirmed breach later low high := by
  have remains (t : Moment) (h : seen.before t = false) : later.before t = false := by
    simp [Moment.before] at h order ⊢
    omega
  cases origin with
  | awaitingEvidence => exact confirmed
  | exact date known => exact ⟨confirmed.1,confirmed.2.1,confirmed.2.2.1,confirmed.2.2.2.1,
      remains _ confirmed.2.2.2.2⟩
  | interval first last known =>
    obtain ⟨l,u,bounds,evidence,occurred,visible⟩ := confirmed
    exact ⟨l,u,bounds,evidence,occurred,remains _ visible⟩

private theorem Claim.confirmed_bounds (c : Claim K P A) (seen lo hi : Moment)
    (confirmed : c.arose.confirmed c.matter.file.ref.occurred seen lo hi) :
    c.bounds seen = .ok ⟨lo,hi,true⟩ ∧ hi.before lo = false := by
  cases h : c.arose with
  | awaitingEvidence => simp [h,Origin.confirmed] at confirmed
  | exact date known =>
    simp only [h,Origin.confirmed] at confirmed
    obtain ⟨rfl,rfl,time,occurred,visible⟩ := confirmed
    exact ⟨by simp [Claim.bounds,h,time,occurred,visible,pure,Except.pure,bind,Except.bind],by simp [Moment.before]⟩
  | interval first last known =>
    simp only [h,Origin.confirmed] at confirmed
    obtain ⟨rfl,rfl,order,time,occurred,visible⟩ := confirmed
    simp [Claim.bounds,h,time,occurred,visible,order,pure,Except.pure,bind,Except.bind]

inductive FilingFact where
  | irrelevant | chronology | confirmed (stamp : Moment) | pending (stamp : Moment)
  deriving DecidableEq

def Filing.fact [DecidableEq Key] [DecidableEq Party] (x : Filing Key Party)
    (ref : Ref Key Party) (cut seen : Moment) : FilingFact :=
  if !(x.ref == ref && x.byParty == ref.creditor && x.against == ref.debtor &&
      x.kind == .delivery && !cut.before x.filed && !x.filed.before ref.occurred) then .irrelevant
  else match x.counts with
    | .pending => .pending x.filed
    | .decided counts known =>
      if seen.before known then .pending x.filed
      else if !counts then .irrelevant
      else if known.before x.filed then .chronology
      else .confirmed x.filed

private def addStamp (stamp : Moment) (prior : Option Moment) := some (prior.elim stamp (earlier stamp))

private def collectFilings (fact : Filing Key Party → FilingFact) :
    List (Filing Key Party) → Option Moment → Option Moment → Except (Issue Key) (Option Moment × Option Moment)
  | [],a,b => .ok (a,b)
  | x :: xs,a,b => match fact x with
    | .irrelevant => collectFilings fact xs a b
    | .chronology => .error .chronology
    | .confirmed t => collectFilings fact xs (addStamp t a) b
    | .pending t => collectFilings fact xs a (addStamp t b)

/-- Два первых по времени обращения: подтверждённое и ещё не подтверждённое. -/
def Roster.firstFiling [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) (cut asOf : Moment) :=
  collectFilings (fun x => x.fact ref cut asOf) r.filings none none

/-- Есть обращение с отметкой не позднее выбранного момента. -/
def filedBy (stamp : Option Moment) (t : Moment) : Prop :=
  ∃ d, stamp = some d ∧ t.before d = false

private theorem addStamp_by (d t : Moment) (old : Option Moment) :
    filedBy (addStamp d old) t ↔ t.before d = false ∨ filedBy old t := by
  cases old with
  | none => simp [filedBy,addStamp,Option.elim]
  | some e =>
    simp [filedBy,addStamp,Option.elim,earlier]
    split <;> simp [Moment.before] at * <;> omega

private theorem collect_error (fact : Filing K P → FilingFact) (xs : List (Filing K P)) (a b) :
    collectFilings fact xs a b = .error .chronology ↔ ∃ x ∈ xs, fact x = .chronology := by
  induction xs generalizing a b with
  | nil => simp [collectFilings]
  | cons x xs ih =>
    cases h : fact x <;> simp [collectFilings,h,ih]

private theorem collect_dates (fact : Filing K P → FilingFact) (xs : List (Filing K P))
    (a b u v : Option Moment) (run : collectFilings fact xs a b = .ok (u,v)) (t : Moment) :
    (filedBy u t ↔ filedBy a t ∨ ∃ x ∈ xs, ∃ d, fact x = .confirmed d ∧ t.before d = false) ∧
    (filedBy v t ↔ filedBy b t ∨ ∃ x ∈ xs, ∃ d, fact x = .pending d ∧ t.before d = false) := by
  induction xs generalizing a b with
  | nil => cases run; simp
  | cons x xs ih =>
    cases h : fact x <;> simp only [collectFilings,h] at run
    all_goals
      have tail := ih _ _ run
      simpa [h,addStamp_by,or_assoc,or_left_comm,or_comm] using tail

theorem Roster.firstFiling_chronology [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref : Ref K P) (cut seen : Moment) :
    r.firstFiling ref cut seen = .error .chronology ↔ ∃ x ∈ r.filings, x.fact ref cut seen = .chronology :=
  collect_error ..

theorem Roster.firstFiling_dates [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref : Ref K P) (cut seen : Moment) (u v : Option Moment)
    (run : r.firstFiling ref cut seen = .ok (u,v)) (t : Moment) :
    (filedBy u t ↔ ∃ x ∈ r.filings, ∃ d, x.fact ref cut seen = .confirmed d ∧ t.before d = false) ∧
    (filedBy v t ↔ ∃ x ∈ r.filings, ∃ d, x.fact ref cut seen = .pending d ∧ t.before d = false) := by
  simpa [filedBy] using collect_dates _ _ _ _ _ _ run t

private theorem collect_error_kind (fact : Filing K P → FilingFact) (xs : List (Filing K P))
    (a b) (e : Issue K) (run : collectFilings fact xs a b = .error e) : e = .chronology := by
  induction xs generalizing a b with
  | nil => cases run
  | cons x xs ih =>
    cases h : fact x <;> simp only [collectFilings,h] at run
    all_goals first | exact Except.error.inj run.symm | exact ih _ _ run

private theorem stamp_ext (a b : Option Moment) (same : ∀ t, filedBy a t ↔ filedBy b t) : a = b := by
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => have bad := same y; simp [filedBy,self] at bad
  | some x =>
    cases b with
    | none => have bad := same x; simp [filedBy,self] at bad
    | some y =>
      have xy := (same x).mp ⟨x,rfl,self x⟩
      have yx := (same y).mpr ⟨y,rfl,self y⟩
      cases x; cases y
      simp [filedBy,Moment.before] at xy yx
      congr <;> omega

/-- Перестановка, дублирование и добавление не относящихся к делу записей
сохраняют результат, включая ошибку хронологии. Достаточно совпадения
наличных значимых фактов, без учёта их порядка и кратности. -/
theorem Roster.firstFiling_ext [DecidableEq K] [DecidableEq P] (r s : Roster K P A)
    (ref : Ref K P) (cut seen : Moment)
    (facts : ∀ (k : FilingFact) (_ : k ≠ .irrelevant),
      (∃ x ∈ r.filings, x.fact ref cut seen = k) ↔ (∃ x ∈ s.filings, x.fact ref cut seen = k)) :
    r.firstFiling ref cut seen = s.firstFiling ref cut seen := by
  have error := (r.firstFiling_chronology ref cut seen).trans
    ((facts .chronology (by decide)).trans (s.firstFiling_chronology ref cut seen).symm)
  cases left : r.firstFiling ref cut seen with
  | error e =>
    obtain rfl := collect_error_kind _ _ _ _ e left
    exact (error.mp left).symm
  | ok pair =>
    cases right : s.firstFiling ref cut seen with
    | error e =>
      obtain rfl := collect_error_kind _ _ _ _ e right
      have bad := error.mpr right
      rw [left] at bad
      contradiction
    | ok other =>
      obtain ⟨a,b⟩ := pair
      obtain ⟨u,v⟩ := other
      have move (kind : Moment → FilingFact) (meaningful : ∀ d, kind d ≠ .irrelevant) (t : Moment) :
          (∃ x ∈ r.filings, ∃ d, x.fact ref cut seen = kind d ∧ t.before d = false) ↔
          (∃ x ∈ s.filings, ∃ d, x.fact ref cut seen = kind d ∧ t.before d = false) := by
        constructor
        · rintro ⟨x,h,d,eq,le⟩
          obtain ⟨y,hy,ey⟩ := (facts _ (meaningful d)).mp ⟨x,h,eq⟩
          exact ⟨y,hy,d,ey,le⟩
        · rintro ⟨y,h,d,eq,le⟩
          obtain ⟨x,hx,ex⟩ := (facts _ (meaningful d)).mpr ⟨y,h,eq⟩
          exact ⟨x,hx,d,ex,le⟩
      have l := r.firstFiling_dates ref cut seen a b left
      have h := s.firstFiling_dates ref cut seen u v right
      have confirmed := stamp_ext a u (fun t => (l t).1.trans
        ((move .confirmed (by intro d; intro bad; cases bad) t).trans (h t).1.symm))
      have pending := stamp_ext b v (fun t => (l t).2.trans
        ((move .pending (by intro d; intro bad; cases bad) t).trans (h t).2.symm))
      rw [confirmed,pending]

/-- Реконструкция на одном срезе: задать одинаковый ответ по всем спорным
подачам выбранного требования, сохраняя отметки подачи и остальные записи. -/
def Filing.resolvePending [DecidableEq K] [DecidableEq P] (x : Filing K P)
    (ref : Ref K P) (cut seen : Moment) (accept : Bool) : Filing K P :=
  match x.fact ref cut seen with
  | .pending _ => {x with counts := .decided accept seen}
  | _ => x

private theorem resolved_fact [DecidableEq K] [DecidableEq P] (x : Filing K P)
    (ref : Ref K P) (cut seen : Moment) (accept : Bool) (clock : seen.before cut = false) :
    (x.resolvePending ref cut seen accept).fact ref cut seen =
      match x.fact ref cut seen with
      | .pending t => if accept then .confirmed t else .irrelevant
      | f => f := by
  unfold Filing.resolvePending
  cases h : x.fact ref cut seen <;> try exact h
  rename_i t
  unfold Filing.fact at h ⊢
  split at h
  · contradiction
  · rename_i relevant
    have inTime : cut.before x.filed = false := by simp at relevant; simp_all
    have visible : seen.before x.filed = false := by simp [Moment.before] at clock inTime ⊢; omega
    have stamp : t = x.filed := by
      split at h <;> repeat' first | split at h | cases h | rfl
    subst t
    split
    · next bad => exact (relevant bad).elim
    · have self : seen.before seen = false := by simp [Moment.before]
      cases accept <;> simp [visible,self]

private theorem resolve_other [DecidableEq K] [DecidableEq P] (x : Filing K P)
    (ref other : Ref K P) (cut seen : Moment) (accept : Bool) (ne : ref ≠ other) :
    (x.resolvePending ref cut seen accept).fact other cut seen = x.fact other cut seen := by
  unfold Filing.resolvePending
  cases h : x.fact ref cut seen <;> try rfl
  have eq : x.ref = ref := by unfold Filing.fact at h; split at h <;> simp_all
  have different : x.ref ≠ other := eq ▸ ne
  simp [Filing.fact,different]

theorem Roster.resolve_other_filing [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref other : Ref K P) (cut seen : Moment) (accept : Bool) (ne : ref ≠ other) :
    ({r with filings := r.filings.map (fun x : Filing K P => x.resolvePending ref cut seen accept)}).firstFiling other cut seen =
      r.firstFiling other cut seen := by
  apply Roster.firstFiling_ext
  intro k _
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,(resolve_other y ref other cut seen accept ne).symm.trans h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,(resolve_other x ref other cut seen accept ne).trans h⟩

private theorem collect_resolved [DecidableEq K] [DecidableEq P]
    (ref : Ref K P) (cut seen : Moment) (clock : seen.before cut = false) (accept : Bool)
    (xs : List (Filing K P)) (acc last : Option Moment)
    (noConfirmed : ∀ x ∈ xs, ∀ t, x.fact ref cut seen ≠ .confirmed t)
    (run : collectFilings (fun x => x.fact ref cut seen) xs none acc = .ok (none,last)) :
    collectFilings (fun x => x.fact ref cut seen) (xs.map (fun x => x.resolvePending ref cut seen accept))
      (if accept then acc else none) none = .ok ((if accept then last else none),none) := by
  induction xs generalizing acc with
  | nil => cases run; rfl
  | cons x xs ih =>
    have tail := ih (noConfirmed := fun y hy => noConfirmed y (List.Mem.tail _ hy))
    cases h : x.fact ref cut seen with
    | confirmed t => exact (noConfirmed x (List.Mem.head _) t h).elim
    | chronology => simp [collectFilings,h] at run
    | irrelevant =>
      simpa [List.map,collectFilings,resolved_fact _ _ _ _ _ clock,h] using
        tail acc (by simpa [collectFilings,h] using run)
    | pending t =>
      have step := tail (addStamp t acc) (by simpa [collectFilings,h] using run)
      cases accept <;> simpa [List.map,collectFilings,resolved_fact _ _ _ _ _ clock,h] using step

theorem Roster.resolve_pending_filing [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref : Ref K P) (cut seen : Moment) (clock : seen.before cut = false) (accept : Bool)
    (last : Option Moment) (run : r.firstFiling ref cut seen = .ok (none,last)) :
    ({r with filings := r.filings.map (fun x : Filing K P => x.resolvePending ref cut seen accept)}).firstFiling ref cut seen =
      .ok ((if accept then last else none),none) := by
  have absent (x : Filing K P) (hx : x ∈ r.filings) (t : Moment) (h : x.fact ref cut seen = .confirmed t) : False := by
    have bad := (r.firstFiling_dates ref cut seen none last run t).1.mpr ⟨x,hx,t,h,by simp [Moment.before]⟩
    simp [filedBy] at bad
  simpa [Roster.firstFiling] using collect_resolved ref cut seen clock accept r.filings none last absent run

/-- Реконструкция, в которой результат проверки может различаться для разных
записей одного требования. -/
def Roster.resolvedFilings [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref : Ref K P) (cut seen : Moment) (accept : Filing K P → Bool) :=
  r.filings.map (fun x => x.resolvePending ref cut seen (accept x))

theorem Roster.resolve_selected_other [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref other : Ref K P) (cut seen : Moment) (accept : Filing K P → Bool) (ne : ref ≠ other) :
    ({r with filings := r.resolvedFilings ref cut seen accept}).firstFiling other cut seen =
      r.firstFiling other cut seen := by
  apply Roster.firstFiling_ext
  intro k _
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,(resolve_other y ref other cut seen (accept y) ne).symm.trans h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,(resolve_other x ref other cut seen (accept x) ne).trans h⟩

/-- На любую дату учитываются ранее подтверждённые обращения и именно те из
спорных, которые были признаны. Ошибки хронологии исключены исходной проверкой. -/
theorem Roster.resolve_selected [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (ref : Ref K P) (cut seen : Moment) (clock : seen.before cut = false)
    (accept : Filing K P → Bool) (known possible : Option Moment)
    (run : r.firstFiling ref cut seen = .ok (known,possible)) :
    let s := {r with filings := r.resolvedFilings ref cut seen accept}
    ∃ first, s.firstFiling ref cut seen = .ok (first,none) ∧
      ∀ t, filedBy first t ↔ ∃ x ∈ r.filings, ∃ d, t.before d = false ∧
        (x.fact ref cut seen = .confirmed d ∨ (x.fact ref cut seen = .pending d ∧ accept x = true)) := by
  let s := {r with filings := r.resolvedFilings ref cut seen accept}
  let mapped (x : Filing K P) := x.resolvePending ref cut seen (accept x)
  have classify (x : Filing K P) := resolved_fact x ref cut seen (accept x) clock
  have confirmed (x : Filing K P) (d : Moment) :
      (mapped x).fact ref cut seen = .confirmed d ↔
      x.fact ref cut seen = .confirmed d ∨ (x.fact ref cut seen = .pending d ∧ accept x = true) := by
    dsimp only [mapped]
    rw [classify x]
    cases x.fact ref cut seen <;> cases accept x <;> simp
  change ∃ first, s.firstFiling ref cut seen = _ ∧ _
  cases result : s.firstFiling ref cut seen with
  | error e =>
    obtain rfl := collect_error_kind _ _ _ _ e result
    obtain ⟨y,hy,bad⟩ := (s.firstFiling_chronology ref cut seen).mp result
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [classify x] at bad
    have old : x.fact ref cut seen = .chronology := by
      cases h : x.fact ref cut seen <;> cases a : accept x <;> simp [h,a] at bad ⊢
    have fail := (r.firstFiling_chronology ref cut seen).mpr ⟨x,hx,old⟩
    rw [run] at fail
    contradiction
  | ok pair =>
    obtain ⟨first,last⟩ := pair
    have dates := s.firstFiling_dates ref cut seen first last result
    have noneLeft : last = none := by
      cases last with
      | none => rfl
      | some t =>
        obtain ⟨x,hx,d,bad,_⟩ := (dates t).2.mp ⟨t,rfl,by simp [Moment.before]⟩
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
        rw [classify y] at bad
        cases h : y.fact ref cut seen <;> cases a : accept y <;> simp [h,a] at bad
    subst last
    refine ⟨first,rfl,fun t => (dates t).1.trans ?_⟩
    constructor
    · rintro ⟨x,hx,d,h,le⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ⟨y,hy,d,le,(confirmed y d).mp h⟩
    · rintro ⟨y,hy,d,le,h⟩
      exact ⟨mapped y,List.mem_map.mpr ⟨y,hy,rfl⟩,d,(confirmed y d).mpr h,le⟩

private def classify [DecidableEq Party] (owners : List Party) (who : Party) (holder : Option Party) : Outcome Party :=
  if owners.all (· == who) && !owners.isEmpty then .preferred holder
  else if owners.contains who then .priorityOpen else .anotherCreditor

/-- Требование остаётся в конкурсе по времени возникновения, если ни у одного
сохранившегося требования верхняя граница не предшествует его нижней границе. -/
def creationCandidates (live : List α) (low high : α → Moment) :=
  live.filter (fun x => !live.any (fun y => (high y).before (low x)))

theorem mem_creationCandidates (live : List α) (low high : α → Moment) (x : α) :
    x ∈ creationCandidates live low high ↔
      x ∈ live ∧ ∀ y ∈ live, (high y).before (low x) = false := by
  rw [creationCandidates,List.mem_filter]
  apply and_congr_right
  intro _
  have noneTrue (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [noneTrue,List.any_eq_true]
  simp

theorem creationCandidates_ext (xs ys : List α) (low high : α → Moment)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) (x : α) :
    x ∈ creationCandidates xs low high ↔ x ∈ creationCandidates ys low high := by
  simp only [mem_creationCandidates,same]

private theorem classify_ext [DecidableEq P] (xs ys : List P) (who : P) (holder : Option P)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : classify xs who holder = classify ys who holder := by
  have allEq : xs.all (· == who) = ys.all (· == who) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,same]
  have containsEq : xs.contains who = ys.contains who := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => List.elem_eq_true_of_mem ((same who).mp (List.mem_of_elem_eq_true h)),
      fun h => List.elem_eq_true_of_mem ((same who).mpr (List.mem_of_elem_eq_true h))⟩
  have emptyEq : xs.isEmpty = ys.isEmpty := by
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => have h := same y; simp at h
    | cons x xs =>
      cases ys with
      | nil => have h := same x; simp at h
      | cons => rfl
  simp only [classify,allEq,containsEq,emptyEq]

/-- Вывод о старшинстве по времени возникновения для выбранного кредитора. -/
def creationPriority [DecidableEq P] (candidates : List α) (owner : α → P)
    (who : P) (holder : Option P) := classify (candidates.map owner) who holder

theorem creationPriority_ext [DecidableEq P] (xs ys : List α) (low high : α → Moment)
    (owner : α → P) (who : P) (holder : Option P) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    creationPriority (creationCandidates xs low high) owner who holder =
      creationPriority (creationCandidates ys low high) owner who holder := by
  apply classify_ext
  intro p
  simp only [List.mem_map,creationCandidates_ext xs ys low high same]

/-- Преимущество по дате возникновения принадлежит кредитору ровно тогда,
когда есть хотя бы один оставшийся претендент и все они представляют его. -/
theorem creationPriority_preferred_iff [DecidableEq P] (cs : List α) (owner : α → P)
    (who : P) (holder : Option P) :
    creationPriority cs owner who holder = .preferred holder ↔
      (∃ x, x ∈ cs) ∧ ∀ x ∈ cs, owner x = who := by
  cases cs with
  | nil => simp [creationPriority,classify,List.isEmpty]
  | cons c cs =>
    have nonempty : ∃ x, x ∈ c :: cs := ⟨c,List.Mem.head _⟩
    simp [nonempty,creationPriority,classify,List.isEmpty,List.all_eq_true,List.mem_map]
    split <;> simp_all

theorem creationPriority_unique [DecidableEq P] (cs : List α) (owner : α → P)
    (a b : P) (holder : Option P)
    (first : creationPriority cs owner a holder = .preferred holder)
    (second : creationPriority cs owner b holder = .preferred holder) : a = b := by
  obtain ⟨⟨x,hx⟩,ha⟩ := (creationPriority_preferred_iff ..).mp first
  obtain ⟨_,hb⟩ := (creationPriority_preferred_iff ..).mp second
  exact (ha x hx).symm.trans (hb x hx)

private def minimumFiling (rows : List (P × Moment)) : Option Moment :=
  rows.head?.map (fun first => rows.foldl (fun d x => earlier d x.2) first.2)

private theorem fold_filed_by (rows : List (P × Moment)) (seed t : Moment) :
    filedBy (some (rows.foldl (fun d x => earlier d x.2) seed)) t ↔
      t.before seed = false ∨ ∃ x ∈ rows, t.before x.2 = false := by
  induction rows generalizing seed with
  | nil => simp [filedBy]
  | cons x xs ih =>
    simp only [List.foldl,ih]
    have h := addStamp_by seed t (some x.2)
    simp [addStamp,Option.elim,filedBy] at h
    simp [h,or_assoc]

private theorem minimumFiling_by (rows : List (P × Moment)) (t : Moment) :
    filedBy (minimumFiling rows) t ↔ ∃ x ∈ rows, t.before x.2 = false := by
  cases rows with
  | nil => simp [minimumFiling,filedBy]
  | cons x xs =>
    change filedBy (some ((x :: xs).foldl _ x.2)) t ↔ _
    rw [fold_filed_by]
    simp

private def pendingChanges [DecidableEq P] (minDate : Moment) (leading : List P)
    (who : P) (holder : Option P) (row : P × Moment) :=
  let result := classify leading who holder
  let alternative := if row.2.before minDate then classify [row.1] who holder
    else if row.2 == minDate then classify (row.1 :: leading) who holder else result
  alternative != result

/-- Решение по первым искам при конкуренции неразличимых по времени возникновения
требований. Спорная дата существенна, если её признание меняет исход для кредитора. -/
def decideFilings [DecidableEq P] (thing : K) (filed pending : List (P × Moment))
    (who : P) (holder : Option P) : Except (Issue K) (Outcome P) :=
  match minimumFiling filed with
  | none => if pending.isEmpty then .ok .priorityOpen else .error (.proof thing)
  | some minDate =>
    let leading := (filed.filter (·.2 == minDate)).map Prod.fst
    if pending.any (pendingChanges minDate leading who holder) then .error (.proof thing)
    else .ok (classify leading who holder)

theorem decideFilings_ext [DecidableEq P] (thing : K) (a b u v : List (P × Moment))
    (who : P) (holder : Option P) (confirmed : ∀ x, x ∈ a ↔ x ∈ b)
    (pending : ∀ x, x ∈ u ↔ x ∈ v) :
    decideFilings thing a u who holder = decideFilings thing b v who holder := by
  have minEq : minimumFiling a = minimumFiling b := by
    apply stamp_ext
    intro t
    simp only [minimumFiling_by,confirmed]
  unfold decideFilings
  rw [minEq]
  cases minimumFiling b with
  | none =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons x xs => have h := pending x; simp at h
    | cons x xs =>
      cases v with
      | nil => have h := pending x; simp at h
      | cons => rfl
  | some t =>
    let owners (rows : List (P × Moment)) := (rows.filter (·.2 == t)).map Prod.fst
    have same : ∀ p, p ∈ owners a ↔ p ∈ owners b := by
      intro p
      simp only [owners,List.mem_map,List.mem_filter,confirmed]
    have base := classify_ext _ _ who holder same
    have change : pendingChanges t (owners a) who holder = pendingChanges t (owners b) who holder := by
      funext x
      have tied := classify_ext (x.1 :: owners a) (x.1 :: owners b) who holder
        (by intro p; simp only [List.mem_cons,same])
      simp only [pendingChanges,base,tied]
    have anyEq : u.any (pendingChanges t (owners a) who holder) =
        v.any (pendingChanges t (owners b) who holder) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,change,pending]
    change (if u.any _ then _ else Except.ok (ε := Issue K) (classify (owners a) who holder)) =
      (if v.any _ then _ else Except.ok (ε := Issue K) (classify (owners b) who holder))
    rw [anyEq,base]

/-- Даже при спорных обращениях решение о предпочтении по первым искам
не может быть вынесено одновременно в пользу двух разных кредиторов. -/
theorem decideFilings_unique [DecidableEq P] (thing : K) (filed pending : List (P × Moment))
    (a b : P) (holder : Option P)
    (first : decideFilings thing filed pending a holder = .ok (.preferred holder))
    (second : decideFilings thing filed pending b holder = .ok (.preferred holder)) : a = b := by
  cases h : minimumFiling filed with
  | none => simp [decideFilings,h] at first; split at first <;> cases first
  | some t =>
    simp only [decideFilings,h] at first second
    split at first <;> try contradiction
    split at second <;> try contradiction
    exact creationPriority_unique (filed.filter (fun row : P × Moment => row.2 == t)) Prod.fst a b holder
      (Except.ok.inj first) (Except.ok.inj second)

private def withDate (who : P) (stamp : Option Moment) (xs : List (P × Moment)) :=
  match stamp with
  | none => xs
  | some t => (who,t) :: xs

private def collectDates (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment)) :
    List (Ref K P) → List (P × Moment) → List (P × Moment) →
      Except (Issue K) (List (P × Moment) × List (P × Moment))
  | [],a,b => .ok (a,b)
  | r :: rs,a,b => match lookup r with
    | .error e => .error e
    | .ok (x,y) => collectDates lookup rs (withDate r.creditor x a) (withDate r.creditor y b)

private theorem withDate_mem (owner : P) (date : Option Moment) (xs : List (P × Moment)) (p : P × Moment) :
    p ∈ withDate owner date xs ↔ p ∈ xs ∨ owner = p.1 ∧ date = some p.2 := by
  cases date <;> cases p <;> simp [withDate,Prod.mk.injEq,or_comm,eq_comm]

private theorem collectDates_mem (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment))
    (rs : List (Ref K P)) (a b u v : List (P × Moment)) (run : collectDates lookup rs a b = .ok (u,v))
    (p : P × Moment) :
    (p ∈ u ↔ p ∈ a ∨ ∃ r ∈ rs, r.creditor = p.1 ∧ ∃ y, lookup r = .ok (some p.2,y)) ∧
    (p ∈ v ↔ p ∈ b ∨ ∃ r ∈ rs, r.creditor = p.1 ∧ ∃ x, lookup r = .ok (x,some p.2)) := by
  induction rs generalizing a b with
  | nil => cases run; simp
  | cons r rs ih =>
    cases h : lookup r with
    | error e => simp [collectDates,h] at run
    | ok pair =>
      obtain ⟨x,y⟩ := pair
      have tail := ih _ _ (by simpa [collectDates,h] using run)
      simpa [withDate_mem,h,or_assoc] using tail

private theorem collectDates_error (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment))
    (onlyChronology : ∀ r e, lookup r = .error e → e = .chronology)
    (rs : List (Ref K P)) (a b : List (P × Moment)) (e : Issue K) :
    collectDates lookup rs a b = .error e ↔ e = .chronology ∧ ∃ r ∈ rs, lookup r = .error .chronology := by
  induction rs generalizing a b with
  | nil => simp [collectDates]
  | cons r rs ih =>
    cases h : lookup r with
    | error bad =>
      obtain rfl := onlyChronology _ _ h
      simp [collectDates,h,eq_comm]
      exact fun _ => ⟨r,Or.inl rfl,h⟩
    | ok pair => cases pair; simp [collectDates,h,ih]

private def filingRoundUsing [DecidableEq P] (thing : K)
    (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment))
    (refs : List (Ref K P)) (who : P) (holder : Option P) := do
  let (a,b) ← collectDates lookup refs [] []
  decideFilings thing a b who holder

/-- Сбор дат для допущенных требований и решение по очерёдности исков. -/
def Roster.filingRound [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (refs : List (Ref K P)) (who : P) (holder : Option P) (cut seen : Moment) :=
  filingRoundUsing r.thing (fun ref => r.firstFiling ref cut seen) refs who holder

theorem Roster.filingRound_ext [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (xs ys : List (Ref K P)) (who : P) (holder : Option P) (cut seen : Moment)
    (same : ∀ ref, ref ∈ xs ↔ ref ∈ ys) :
    r.filingRound xs who holder cut seen = r.filingRound ys who holder cut seen := by
  let lookup := fun ref => r.firstFiling ref cut seen
  have onlyBad : ∀ ref e, lookup ref = .error e → e = .chronology :=
    fun ref e run => collect_error_kind _ _ _ _ e run
  have errors (e : Issue K) : collectDates lookup xs [] [] = .error e ↔
      collectDates lookup ys [] [] = .error e := by
    simp only [collectDates_error _ onlyBad,same]
  unfold Roster.filingRound filingRoundUsing
  change (collectDates lookup xs [] [] >>= _) = (collectDates lookup ys [] [] >>= _)
  cases l : collectDates lookup xs [] [] with
  | error bad => rw [(errors bad).mp l]
  | ok pair =>
    cases h : collectDates lookup ys [] [] with
    | error bad => have badRun := (errors bad).mpr h; rw [l] at badRun; contradiction
    | ok pair' =>
      obtain ⟨a,b⟩ := pair
      obtain ⟨u,v⟩ := pair'
      apply decideFilings_ext
      · intro p
        apply (collectDates_mem _ _ _ _ _ _ l p).1.trans
        simpa only [same] using (collectDates_mem _ _ _ _ _ _ h p).1.symm
      · intro p
        apply (collectDates_mem _ _ _ _ _ _ l p).2.trans
        simpa only [same] using (collectDates_mem _ _ _ _ _ _ h p).2.symm

private def rankAdmittedUsing [DecidableEq P] (thing : K) (rows : List α)
    (low high : α → Moment) (established : α → Bool) (ref : α → Ref K P)
    (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment))
    (who : P) (holder : Option P) : Except (Issue K) (Outcome P) := do
  let candidates := creationCandidates rows low high
  let byCreation := creationPriority candidates (fun x => (ref x).creditor) who holder
  if byCreation != .priorityOpen then return byCreation
  if candidates.any (fun x => !established x) then throw (.proof thing)
  filingRoundUsing thing lookup (candidates.map ref) who holder

/-- Решение после допуска требований к конкурсу, включая проверку окончательности
дат возникновения и обращение к фактическому журналу исков. -/
def Roster.rankAdmitted [DecidableEq K] [DecidableEq P] (r : Roster K P A) (rows : List α)
    (low high : α → Moment) (established : α → Bool) (ref : α → Ref K P)
    (who : P) (holder : Option P) (cut seen : Moment) :=
  rankAdmittedUsing r.thing rows low high established ref
    (fun claim => r.firstFiling claim cut seen) who holder

theorem Roster.rankAdmitted_ext [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (xs ys : List α) (low high : α → Moment) (established : α → Bool) (ref : α → Ref K P)
    (who : P) (holder : Option P) (cut seen : Moment) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    r.rankAdmitted xs low high established ref who holder cut seen =
      r.rankAdmitted ys low high established ref who holder cut seen := by
  let cx := creationCandidates xs low high
  let cy := creationCandidates ys low high
  have members : ∀ x, x ∈ cx ↔ x ∈ cy := creationCandidates_ext xs ys low high same
  have dates : cx.any (fun x => !established x) = cy.any (fun x => !established x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,members]
  have suits := r.filingRound_ext (cx.map ref) (cy.map ref) who holder cut seen
    (by intro k; simp only [List.mem_map,members])
  unfold Roster.filingRound at suits
  unfold Roster.rankAdmitted rankAdmittedUsing
  dsimp only
  rw [creationPriority_ext xs ys low high _ who holder same]
  change (if _ then _ else if cx.any _ then _ else _) = _
  rw [dates,suits]
  rfl

private def collectClaims [DecidableEq ι] (key : α → Option ι) (inspect : α → Except (Issue K) (Option β)) :
    List α → List ι → List β → Except (Issue K) (List β)
  | [],_,live => .ok live
  | c :: cs,seen,live => match key c with
    | none => collectClaims key inspect cs seen live
    | some k =>
      if seen.contains k then .error .scope else
      match inspect c with
      | .error e => .error e
      | .ok none => collectClaims key inspect cs (k :: seen) live
      | .ok (some row) => collectClaims key inspect cs (k :: seen) (row :: live)

private theorem collectClaims_mem [DecidableEq ι] (key : α → Option ι)
    (inspect : α → Except (Issue K) (Option β)) (cs : List α) (seen : List ι) (live out : List β)
    (run : collectClaims key inspect cs seen live = .ok out) (row : β) :
    row ∈ out ↔ row ∈ live ∨ ∃ c ∈ cs, (key c).isSome = true ∧ inspect c = .ok (some row) := by
  induction cs generalizing seen live with
  | nil => cases run; simp
  | cons c cs ih =>
    cases hk : key c with
    | none =>
      simpa [hk] using ih _ _ (by simpa [collectClaims,hk] using run)
    | some k =>
      cases dup : seen.contains k <;> simp only [collectClaims,hk,dup] at run
      next =>
        cases hi : inspect c with
        | error e => simp [hi] at run
        | ok opt =>
          cases opt with
          | none => simpa [hk,hi] using ih _ _ (by simpa [hi] using run)
          | some x =>
            have tail := ih (k :: seen) (x :: live) (by simpa [hi] using run)
            simpa [hk,hi,List.mem_cons,or_assoc,or_left_comm,or_comm,show (row = x) ↔ x = row from eq_comm] using tail
      next => contradiction

private def Roster.admissionKey [DecidableEq K] [DecidableEq P]
    (r : Roster K P A) (c : Claim K P A) : Option (Ref K P) :=
  if c.thing != r.thing || c.matter.file.ref.debtor != r.debtor then none else some c.matter.file.ref

private def Roster.inspectClaim [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (give : Right → K → Option A) (holder : Option P) (cut seen : Moment)
    (c : Claim K P A) : Except (Issue K) (Option (Claim K P A × Bounds)) := do
  let ref := c.matter.file.ref
  if (← c.obstacle give cut seen).isSome then return none
  if let some old ← r.conveyance ref c.right c.arose cut seen then
    if old == .alreadyDelivered then return none
    let some retained := c.afterReturn.atTime seen | throw (.proof ref.duty)
    if !retained then return none
  if holder.isSome && c.right != .real .ownership then
    let some compatible := c.compatibleWithOccupancy.atTime seen | throw (.proof ref.duty)
    if !compatible then return none
  return some (c,← c.bounds seen)

private def keysFit [DecidableEq ι] (key : α → Option ι) (cs : List α) (seen : List ι) :=
  ∀ k, (cs.filter (fun c => key c == some k)).length ≤ (if seen.contains k then 0 else 1)

private theorem keysFit_cons [DecidableEq ι] (key : α → Option ι) (c : α) (cs : List α) (seen : List ι)
    (k : ι) (hk : key c = some k) :
    keysFit key (c :: cs) seen ↔ seen.contains k = false ∧ keysFit key cs (k :: seen) := by
  constructor
  · intro fit
    have front := fit k
    simp [List.filter,hk] at front
    cases h : seen.contains k <;> simp [h] at front ⊢
    intro j
    by_cases eq : k = j
    · subst j
      simpa [List.contains,List.elem] using front
    · have diff : (some k == some j) = false := by simpa using eq
      have rev : (j == k) = false := by simpa using Ne.symm eq
      simpa [List.filter,hk,diff,List.contains,List.elem,rev] using fit j
  · rintro ⟨fresh,tail⟩ j
    have bound := tail j
    by_cases eq : k = j
    · subst j
      simp [List.contains,List.elem] at bound
      simp [List.filter,hk,fresh,bound]
    · have diff : (some k == some j) = false := by simpa using eq
      have rev : (j == k) = false := by simpa using Ne.symm eq
      simpa [List.filter,hk,diff,List.contains,List.elem,rev] using bound

private theorem collectClaims_ok [DecidableEq ι] (key : α → Option ι)
    (inspect : α → Except (Issue K) (Option β)) (cs : List α) (seen : List ι) (live : List β) :
    (∃ out, collectClaims key inspect cs seen live = .ok out) ↔
      keysFit key cs seen ∧ ∀ c ∈ cs, (key c).isSome = true → ∃ v, inspect c = .ok v := by
  induction cs generalizing seen live with
  | nil => simp [collectClaims,keysFit]
  | cons c cs ih =>
    cases hk : key c with
    | none => simpa [collectClaims,keysFit,List.filter,hk] using ih seen live
    | some k =>
      rw [keysFit_cons _ _ _ _ _ hk]
      cases dup : seen.contains k <;> simp [collectClaims,hk,dup]
      cases hi : inspect c with
      | error e => simp [hi]
      | ok v =>
        cases v <;> simp [hi,ih,and_assoc]

private def Roster.competitionUsing [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (rows : List (Claim K P A)) (who : P) (give : Right → K → Option A)
    (holder : Option P) (cut seen : Moment)
    (lookup : Ref K P → Except (Issue K) (Option Moment × Option Moment)) := do
  let live ← collectClaims r.admissionKey (r.inspectClaim give holder cut seen) rows [] []
  rankAdmittedUsing r.thing live (·.2.low) (·.2.high) (·.2.final)
    (fun x => x.1.matter.file.ref) lookup who holder

/-- Конкурс по исходным записям, включая допуск. -/
def Roster.competition [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (rows : List (Claim K P A)) (who : P) (give : Right → K → Option A)
    (holder : Option P) (cut seen : Moment) :=
  r.competitionUsing rows who give holder cut seen (fun ref => r.firstFiling ref cut seen)

/-- При совпадении записей и кратности относящихся к делу ссылок сохраняется
любой определённый исход конкурса. При нескольких ошибках первой может
оказаться разная диагностика. -/
theorem Roster.competition_ext [DecidableEq K] [DecidableEq P] [DecidableEq A] (r : Roster K P A)
    (xs ys : List (Claim K P A)) (who : P) (give : Right → K → Option A)
    (holder : Option P) (cut seen : Moment) (same : ∀ c, c ∈ xs ↔ c ∈ ys)
    (counts : ∀ ref : Ref K P,
      (xs.filter (fun c => r.admissionKey c == some ref)).length =
      (ys.filter (fun c => r.admissionKey c == some ref)).length) :
    (r.competition xs who give holder cut seen).toOption =
      (r.competition ys who give holder cut seen).toOption := by
  let inspect := r.inspectClaim give holder cut seen
  have success : (∃ o, collectClaims r.admissionKey inspect xs [] [] = .ok o) ↔
      ∃ o, collectClaims r.admissionKey inspect ys [] [] = .ok o := by
    simp only [collectClaims_ok,keysFit,counts,same]
  unfold Roster.competition Roster.competitionUsing
  cases hx : collectClaims r.admissionKey inspect xs [] [] with
  | error ex =>
    cases hy : collectClaims r.admissionKey inspect ys [] [] with
    | error ey => simp [inspect] at hx hy; simp [hx,hy,bind,Except.bind,Except.toOption]
    | ok b => obtain ⟨_,bad⟩ := success.mpr ⟨b,hy⟩; rw [hx] at bad; contradiction
  | ok a =>
    obtain ⟨b,hy⟩ := success.mp ⟨a,hx⟩
    have mem : ∀ row, row ∈ a ↔ row ∈ b := by
      intro row
      rw [collectClaims_mem _ _ _ _ _ _ hx,collectClaims_mem _ _ _ _ _ _ hy]
      simp only [same]
    have rank := r.rankAdmitted_ext a b (·.2.low) (·.2.high) (·.2.final)
      (fun x => x.1.matter.file.ref) who holder cut seen mem
    unfold Roster.rankAdmitted at rank
    simp [inspect] at hx hy
    simp [hx,hy,bind,Except.bind,rank]

private def Roster.rankUsing [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (target : Claim Key Party Act) (give : Right → Key → Option Act)
    (holder : Option Party) (cut asOf : Moment)
    (filing : Ref Key Party → Except (Issue Key) (Option Moment × Option Moment)) : Except (Issue Key) (Outcome Party) :=
  r.competitionUsing r.claims target.matter.file.ref.creditor give holder cut asOf filing

/-- Записи, по которым проверяется однозначность требования к данной вещи. -/
def Roster.claimRecords [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) :=
  r.claims.filter (fun x => x.thing == r.thing && x.matter.file.ref == ref)

private def Roster.findClaim [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act)
    (ref : Ref Key Party) : Except (Issue Key) (Claim Key Party Act) := do
  let [c] := r.claimRecords ref | throw .scope
  if ref.debtor != r.debtor then throw .scope
  return c

private def Roster.prepareAssessment [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (ref : Ref Key Party) (give : Right → Key → Option Act) (cut asOf : Moment)
    : Except (Issue Key) (Sum (Outcome Party) (Claim Key Party Act × Option Party)) := do
  if asOf.before cut then throw .chronology
  if r.completeThrough.before cut then throw .incomplete
  let c ← r.findClaim ref
  if let some status ← c.obstacle give cut asOf then
    if status == .damagesChosen then
      if (← r.conveyance ref c.right c.arose cut asOf) == some .alreadyDelivered then
        return .inl .alreadyDelivered
    return .inl status
  let history ← r.conveyance ref c.right c.arose cut asOf
  if history == some .alreadyDelivered then return .inl .alreadyDelivered
  let holding ← r.holding cut asOf
  if history == some .propertyPassed && !(holding matches .conveyed ..) then
    let some retained := c.afterReturn.atTime asOf | throw (.proof ref.duty)
    if !retained then return .inl .propertyPassed
  match holding with
  | .absent => return .inl .unavailable
  | .conveyed .. => return .inl .propertyPassed
  | .temporary who _ =>
    if who == r.debtor then throw .scope
    if c.right != .real .ownership then
      let some ok := c.compatibleWithOccupancy.atTime asOf | throw (.proof ref.duty)
      if !ok then return .inl .unavailable
    return .inr (c,some who)
  | .debtor => return .inr (c,none)

private def Roster.assessUsing [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (ref : Ref Key Party) (give : Right → Key → Option Act) (cut asOf : Moment)
    (filing : Ref Key Party → Except (Issue Key) (Option Moment × Option Moment)) :
    Except (Issue Key) (Outcome Party) := do
  match ← r.prepareAssessment ref give cut asOf with
  | .inl outcome => return outcome
  | .inr (c,holder) => r.rankUsing c give holder cut asOf filing

def Roster.assess [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (ref : Ref Key Party) (give : Right → Key → Option Act) (cut asOf : Moment) :=
  r.assessUsing ref give cut asOf (fun claim => r.firstFiling claim cut asOf)

/-- Для любого числа претендентов результат по вещи зависит от журнала
обращений только через относящиеся к требованиям сведения об исках. -/
theorem Roster.assess_filing_ext [DecidableEq K] [DecidableEq P] [DecidableEq A] (r : Roster K P A)
    (rows : List (Filing K P)) (give : Right → K → Option A) (cut seen : Moment)
    (facts : ∀ (ref : Ref K P) (k : FilingFact) (_ : k ≠ .irrelevant),
      (∃ x ∈ rows, x.fact ref cut seen = k) ↔ (∃ x ∈ r.filings, x.fact ref cut seen = k)) :
    ∀ ref, ({r with filings := rows}).assess ref give cut seen = r.assess ref give cut seen := by
  let s := {r with filings := rows}
  have same : (fun ref => s.firstFiling ref cut seen) = (fun ref => r.firstFiling ref cut seen) :=
    funext fun ref => s.firstFiling_ext r ref cut seen (facts ref)
  intro ref
  change s.assessUsing ref give cut seen _ = r.assessUsing ref give cut seen _
  rw [same]
  rfl

private theorem Roster.findClaim_reorder [DecidableEq K] [DecidableEq P]
    (r : Roster K P A) (rows : List (Claim K P A)) (ref : Ref K P)
    (same : ∀ c, c ∈ rows ↔ c ∈ r.claims)
    (counts : ∀ p : Claim K P A → Bool, (rows.filter p).length = (r.claims.filter p).length) :
    ({r with claims := rows}).findClaim ref = r.findClaim ref := by
  let s := {r with claims := rows}
  have len : (s.claimRecords ref).length = (r.claimRecords ref).length := counts _
  have mem : ∀ c, c ∈ s.claimRecords ref ↔ c ∈ r.claimRecords ref := by
    intro c
    simp only [s,Roster.claimRecords,List.mem_filter,same]
  change s.findClaim ref = _
  unfold Roster.findClaim
  cases hs : s.claimRecords ref with
  | nil => cases hr : r.claimRecords ref <;> simp_all
  | cons c cs =>
    cases cs with
    | nil =>
      cases hr : r.claimRecords ref with
      | nil => simp_all
      | cons d ds =>
        cases ds with
        | nil =>
          have eq := mem c
          simp [hs,hr] at eq
          subst d; rfl
        | cons => simp_all
    | cons => cases hr : r.claimRecords ref with
      | nil => simp_all
      | cons d ds => cases ds <;> simp_all

/-- Перечисление тех же исходных требований с сохранением кратности не меняет
ни одного определённого решения по вещи для любого запрошенного требования. -/
theorem Roster.assess_reorder [DecidableEq K] [DecidableEq P] [DecidableEq A] (r : Roster K P A)
    (rows : List (Claim K P A)) (ref : Ref K P) (give : Right → K → Option A)
    (cut seen : Moment) (same : ∀ c, c ∈ rows ↔ c ∈ r.claims)
    (counts : ∀ p : Claim K P A → Bool, (rows.filter p).length = (r.claims.filter p).length) :
    (({r with claims := rows}).assess ref give cut seen).toOption =
      (r.assess ref give cut seen).toOption := by
  let s := {r with claims := rows}
  have rank (c : Claim K P A) (holder) :
      (s.rankUsing c give holder cut seen (fun k => s.firstFiling k cut seen)).toOption =
      (r.rankUsing c give holder cut seen (fun k => r.firstFiling k cut seen)).toOption :=
    r.competition_ext rows r.claims c.matter.file.ref.creditor give holder cut seen same (fun _ => counts _)
  have lookup : s.findClaim ref = r.findClaim ref := r.findClaim_reorder rows ref same counts
  have prepare : s.prepareAssessment ref give cut seen = r.prepareAssessment ref give cut seen := by
    unfold Roster.prepareAssessment
    rw [lookup]
    rfl
  change (s.assess ref give cut seen).toOption = _
  unfold Roster.assess Roster.assessUsing
  rw [prepare]
  cases r.prepareAssessment ref give cut seen with
  | error => rfl
  | ok step => cases step with
    | inl => rfl
    | inr request => exact rank request.1 request.2

/-- Два сохраняющихся требования к одной вещи. Сравниваются даты возникновения
самих обязательств, а не даты просрочки или обращения в суд. -/
structure PriorityPair (Key Party Act : Type) where
  roster : Roster Key Party Act
  first : Claim Key Party Act
  second : Claim Key Party Act
  give : Right → Key → Option Act
  /-- Верхняя граница возникновения первого требования. -/
  firstDate : Moment
  /-- Нижняя граница возникновения второго требования. -/
  secondDate : Moment

private def PriorityPair.withOrigins [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) (order : Moment → Moment → Prop) : Prop :=
  let r := p.roster
  let a := p.first.matter.file.ref
  let b := p.second.matter.file.ref
  (r.claims = [p.first,p.second] ∨ r.claims = [p.second,p.first]) ∧ r.changes = [] ∧ r.initial = .debtor ∧
  p.first.thing = r.thing ∧ p.second.thing = r.thing ∧
  a.debtor = r.debtor ∧ b.debtor = r.debtor ∧ a.creditor ≠ b.creditor ∧
  p.first.obstacle p.give cut known = .ok none ∧ p.second.obstacle p.give cut known = .ok none ∧
  (∃ lo hi, p.first.arose.confirmed a.occurred known lo p.firstDate ∧
    p.second.arose.confirmed b.occurred known p.secondDate hi ∧ order lo hi) ∧
  known.before cut = false ∧ r.completeThrough.before cut = false

def PriorityPair.supported [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) :=
  p.withOrigins cut known (fun _ _ => p.firstDate.before p.secondDate = true)

def PriorityPair.overlapping [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) :=
  p.withOrigins cut known (fun lo hi => p.firstDate.before p.secondDate = false ∧ hi.before lo = false)

/-- На том же срезе позднее исследование доказательств может выявить новое
препятствие. Если оба притязания сохранились, установленные границы и приоритет
можно повторно использовать без нового подтверждения дат. -/
theorem PriorityPair.supported_later [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut seen later : Moment) (valid : p.supported cut seen)
    (order : later.before seen = false)
    (firstLive : p.first.obstacle p.give cut later = .ok none)
    (secondLive : p.second.obstacle p.give cut later = .ok none) : p.supported cut later := by
  obtain ⟨claims,changes,held,thingA,thingB,debtorA,debtorB,distinct,_,_,
    ⟨lo,hi,first,second,priority⟩,clock,complete⟩ := valid
  refine ⟨claims,changes,held,thingA,thingB,debtorA,debtorB,distinct,firstLive,secondLive,
    ⟨lo,hi,Origin.confirmed_later _ _ _ _ _ _ first order,Origin.confirmed_later _ _ _ _ _ _ second order,priority⟩,?_,complete⟩
  simp [Moment.before] at order clock ⊢
  omega

theorem PriorityPair.priority [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) (valid : p.supported cut known) :
    p.roster.assess p.first.matter.file.ref p.give cut known = .ok (.preferred none) ∧
    p.roster.assess p.second.matter.file.ref p.give cut known = .ok .anotherCreditor := by
  obtain ⟨claims,changes,held,thingA,thingB,debtorA,debtorB,distinct,readyA,readyB,
    ⟨lo,hi,hlo,hhi,priority⟩,clock,complete⟩ := valid
  obtain ⟨boundsA,orderedA⟩ := p.first.confirmed_bounds _ _ _ hlo
  obtain ⟨boundsB,orderedB⟩ := p.second.confirmed_bounds _ _ _ hhi
  have refs : p.first.matter.file.ref ≠ p.second.matter.file.ref :=
    fun h => distinct (congrArg Ref.creditor h)
  have no {T : Type} [DecidableEq T] {a b : T} (ne : a ≠ b) : (a == b) = false := by simpa using ne
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  have next : hi.before lo = false := by simp [Moment.before] at priority orderedA orderedB ⊢; omega
  rcases claims with claims | claims <;>
    simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,Roster.claimRecords,Roster.conveyance,Roster.holding,Roster.rankUsing,Roster.competitionUsing,collectClaims,Roster.admissionKey,Roster.inspectClaim,rankAdmittedUsing,filingRoundUsing,collectDates,withDate,decideFilings,minimumFiling,pendingChanges,creationCandidates,creationPriority,classify,
    claims,changes,held,thingA,thingB,debtorA,debtorB,no refs,no (Ne.symm refs),no distinct,no (Ne.symm distinct),
    readyA,readyB,boundsA,boundsB,orderedA,orderedB,self,next,priority,clock,complete,List.filter,
    List.contains,List.elem,List.isEmpty,List.forIn,List.forIn.loop,Option.any,pure,Except.pure,bind,Except.bind]

/-- При пересечении подтверждённых интервалов решающей становится дата
первого учтённого иска об истребовании вещи. -/
def filingPriority (own other : Option Moment) : Outcome P :=
  match own,other with
  | none,none => .priorityOpen
  | some _,none => .preferred none
  | none,some _ => .anotherCreditor
  | some x,some y => if x.before y then .preferred none else if y.before x then .anotherCreditor else .priorityOpen

theorem PriorityPair.by_filings [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) (valid : p.overlapping cut known)
    (a b : Option Moment)
    (filingA : p.roster.firstFiling p.first.matter.file.ref cut known = .ok (a,none))
    (filingB : p.roster.firstFiling p.second.matter.file.ref cut known = .ok (b,none)) :
    p.roster.assess p.first.matter.file.ref p.give cut known = .ok (filingPriority a b) ∧
    p.roster.assess p.second.matter.file.ref p.give cut known = .ok (filingPriority b a) := by
  obtain ⟨claims,changes,held,thingA,thingB,debtorA,debtorB,distinct,readyA,readyB,
    ⟨lo,hi,hlo,hhi,priority,next⟩,clock,complete⟩ := valid
  obtain ⟨boundsA,orderedA⟩ := p.first.confirmed_bounds _ _ _ hlo
  obtain ⟨boundsB,orderedB⟩ := p.second.confirmed_bounds _ _ _ hhi
  have refs : p.first.matter.file.ref ≠ p.second.matter.file.ref :=
    fun h => distinct (congrArg Ref.creditor h)
  have no {T : Type} [DecidableEq T] {a b : T} (ne : a ≠ b) : (a == b) = false := by simpa using ne
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  rcases claims with claims | claims <;>
    simp [filingA,filingB,filingPriority,Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,Roster.claimRecords,Roster.conveyance,Roster.holding,Roster.rankUsing,Roster.competitionUsing,collectClaims,Roster.admissionKey,Roster.inspectClaim,rankAdmittedUsing,filingRoundUsing,collectDates,withDate,decideFilings,minimumFiling,pendingChanges,creationCandidates,creationPriority,classify,
    claims,changes,held,thingA,thingB,debtorA,debtorB,no refs,no (Ne.symm refs),no distinct,no (Ne.symm distinct),
    readyA,readyB,boundsA,boundsB,orderedA,orderedB,self,next,priority,clock,complete,List.filter,
    List.contains,List.elem,List.isEmpty,List.forIn,List.forIn.loop,Option.any,earlier,List.foldl,pure,Except.pure,bind,Except.bind]
  all_goals cases a <;> cases b <;>
    simp [filingPriority,withDate,minimumFiling,pendingChanges,List.filter,List.foldl,List.isEmpty,List.elem,List.contains,classify,
      self,no distinct,no (Ne.symm distinct),earlier,pure,Except.pure,bind,Except.bind]

  all_goals try exact distinct
  all_goals try exact Ne.symm distinct
  all_goals
    rename_i x y
    have order : (x.before y = true ∧ y.before x = false ∧ x ≠ y) ∨
        (y.before x = true ∧ x.before y = false ∧ x ≠ y) ∨ x = y := by
      cases x; cases y
      simp [Moment.before,Surety.Moment.mk.injEq]
      omega
    rcases order with ⟨xy,yx,ne⟩ | ⟨yx,xy,ne⟩ | rfl <;>
      simp [*,List.filter,List.elem,List.contains,List.isEmpty,Ne.symm, self]

/-- Первый кредитор имеет только спорное обращение, второй — подтверждённое.
Результат по обоим требованиям определён ровно тогда, когда даже самый
ранний спорный иск подан позже подтверждённого. -/
theorem PriorityPair.disputed_filing [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) (valid : p.overlapping cut known)
    (possible confirmed : Moment)
    (filingA : p.roster.firstFiling p.first.matter.file.ref cut known = .ok (none,some possible))
    (filingB : p.roster.firstFiling p.second.matter.file.ref cut known = .ok (some confirmed,none)) :
    let fixed := confirmed.before possible
    p.roster.assess p.first.matter.file.ref p.give cut known =
      (if fixed then .ok .anotherCreditor else .error (.proof p.roster.thing)) ∧
    p.roster.assess p.second.matter.file.ref p.give cut known =
      (if fixed then .ok (.preferred none) else .error (.proof p.roster.thing)) := by
  obtain ⟨claims,changes,held,thingA,thingB,debtorA,debtorB,distinct,readyA,readyB,
    ⟨lo,hi,hlo,hhi,priority,next⟩,clock,complete⟩ := valid
  obtain ⟨boundsA,orderedA⟩ := p.first.confirmed_bounds _ _ _ hlo
  obtain ⟨boundsB,orderedB⟩ := p.second.confirmed_bounds _ _ _ hhi
  have refs : p.first.matter.file.ref ≠ p.second.matter.file.ref :=
    fun h => distinct (congrArg Ref.creditor h)
  have no {T : Type} [DecidableEq T] {a b : T} (ne : a ≠ b) : (a == b) = false := by simpa using ne
  have self (t : Moment) : t.before t = false := by simp [Moment.before]
  cases time : possible.before confirmed <;> by_cases equal : possible = confirmed <;>
    rcases claims with claims | claims <;>
    simp [time,equal,filingA,filingB,Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,Roster.claimRecords,Roster.conveyance,Roster.holding,Roster.rankUsing,Roster.competitionUsing,collectClaims,Roster.admissionKey,Roster.inspectClaim,rankAdmittedUsing,filingRoundUsing,collectDates,withDate,decideFilings,minimumFiling,pendingChanges,creationCandidates,creationPriority,classify,
    claims,changes,held,thingA,thingB,debtorA,debtorB,no refs,no (Ne.symm refs),no distinct,no (Ne.symm distinct),
    readyA,readyB,boundsA,boundsB,orderedA,orderedB,self,next,priority,clock,complete,List.filter,
    List.contains,List.elem,List.isEmpty,List.forIn,List.forIn.loop,Option.any,distinct,Ne.symm distinct,earlier,List.foldl,pure,Except.pure,bind,Except.bind]
  all_goals try (subst possible; simp [self] at *)
  all_goals try
    have later : confirmed.before possible = true := by
      cases possible; cases confirmed; simp [Moment.before,Surety.Moment.mk.injEq] at *; omega
    simp [later,no equal]
  all_goals try
    have earlierDate : confirmed.before possible = false := by simp [Moment.before] at time ⊢; omega
    simp [earlierDate,no equal]

theorem PriorityPair.open_without_filings [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (p : PriorityPair Key Party Act) (cut known : Moment) (valid : p.overlapping cut known)
    (empty : p.roster.filings = []) :
    p.roster.assess p.first.matter.file.ref p.give cut known = .ok .priorityOpen ∧
    p.roster.assess p.second.matter.file.ref p.give cut known = .ok .priorityOpen := by
  apply p.by_filings cut known valid none none <;>
    simp [Roster.firstFiling,empty,collectFilings]

/-- Преимущество по ст. 398 соединяется с общими условиями понуждения
по ст. 308.3. Содержание и стороны требования остаются договорными. -/
def Roster.MayObtain [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (c : Claim Key Party Act) (give : Right → Key → Option Act)
    (cut asOf : Moment) : Prop :=
  let duty := c.matter.performance.obligation.duty
  let current := {c.matter.performance with asOf := cut.day}
  c ∈ r.claims ∧ (∃ joined, r.assess c.matter.file.ref give cut asOf = .ok (.preferred joined)) ∧
    current.MayDemandInKind duty.creditor duty.debtor duty.content

theorem Roster.mayObtain_reorder [DecidableEq K] [DecidableEq P] [DecidableEq A] (r : Roster K P A)
    (rows : List (Claim K P A)) (c : Claim K P A) (give : Right → K → Option A)
    (cut seen : Moment) (same : ∀ x, x ∈ rows ↔ x ∈ r.claims)
    (counts : ∀ p : Claim K P A → Bool, (rows.filter p).length = (r.claims.filter p).length) :
    ({r with claims := rows}).MayObtain c give cut seen ↔ r.MayObtain c give cut seen := by
  have eq := r.assess_reorder rows c.matter.file.ref give cut seen same counts
  have ok (x : Except (Issue K) (Outcome P)) (h : Option P) :
      x = .ok (.preferred h) ↔ x.toOption = some (.preferred h) := by cases x <;> simp [Except.toOption]
  simp only [Roster.MayObtain,ok,eq,same]

/-- В том числе сохраняется право конкретного кредитора получить вещь:
проверяются состав реестра, его решение и общие условия понуждения. -/
theorem Roster.mayObtain_filing_ext [DecidableEq K] [DecidableEq P] [DecidableEq A] (r : Roster K P A)
    (rows : List (Filing K P)) (give : Right → K → Option A) (cut seen : Moment)
    (facts : ∀ (ref : Ref K P) (k : FilingFact) (_ : k ≠ .irrelevant),
      (∃ x ∈ rows, x.fact ref cut seen = k) ↔ (∃ x ∈ r.filings, x.fact ref cut seen = k))
    (c : Claim K P A) :
    ({r with filings := rows}).MayObtain c give cut seen ↔ r.MayObtain c give cut seen := by
  simp only [Roster.MayObtain,r.assess_filing_ext rows give cut seen facts]

theorem noOriginalOrderAfterThirdPartyTitle [DecidableEq Key] [DecidableEq Party] [DecidableEq Act]
    (r : Roster Key Party Act) (c : Claim Key Party Act) (give : Right → Key → Option Act)
    (cut asOf : Moment) (passed : r.assess c.matter.file.ref give cut asOf = .ok .propertyPassed) :
    ¬ r.MayObtain c give cut asOf := by
  rintro ⟨_,⟨holder,elected⟩,_⟩
  rw [passed] at elected
  cases elected

/-- Файл самостоятельных потерь при сохранении требования о передаче. -/
def Claim.independentFile [DecidableEq K] [DecidableEq P] (c : Claim K P A)
    (ref : Ref K P) : File K P :=
  let f := c.matter.file
  {f with
    heads := f.heads.filter (fun h => !c.substituteHeads.contains h.id)
    creditorConduct := f.creditorConduct.filter (fun review => match review.target with
      | .head id => review.ref != ref || !c.substituteHeads.contains id | _ => true)
    prior404 := f.prior404.filter (fun entry => !c.substituteHeads.contains entry.1)
    receipts := f.receipts.filter (fun p => match p.credit with
      | .restored id => !c.substituteHeads.contains id | _ => true)}

/-- При требовании вещи возмещаются самостоятельные потери, например из-за
задержки. При действительном выборе убытков взамен вещи расчёт включает
также доказанную стоимость утраченного исполнения. -/
def Roster.money {PaymentAct : Type} [DecidableEq Key] [DecidableEq Party] (r : Roster Key Party Act) (ref : Ref Key Party)
    (cut asOf : Moment) (pay : Key → Nat → PaymentAct) : Except (Issue Key) (Award Party PaymentAct) := do
  if asOf.before cut then throw .chronology
  if r.completeThrough.before cut then throw .incomplete
  let c ← r.findClaim ref
  let m := c.matter
  let f := m.file
  if ref != m.breach.ref || m.contract != ref.contract || m.principalDuty != ref.duty then throw .scope
  if f.completeThrough.before cut then throw (.damages .incomplete)
  if c.substituteHeads.any (fun id => !f.heads.any (·.id == id)) then throw .scope
  let instead ← c.wantsMoney cut asOf
  if instead then
    let some applies := c.applicable.atTime asOf | throw (.proof ref.duty)
    if !applies then throw .scope
  let done := match m.performance.obligation.history with
    | .pending => false | .fulfilled event => event.day ≤ cut.day
  let previous := f.receipts.filter (fun row => row.ref == ref && !cut.before row.when &&
    row.credit == .paidDamages && row.amount > 0 && c.substitutePayments.contains row.id)
  let award := fun (file : File Key Party) =>
    (PenaltyRecovery.award file m.breach m.sanction m.lossRule
      (m.lossChoices.getD ⟨f.completeThrough,[]⟩) cut asOf pay).mapError Issue.damages
  let withValue : Except (Issue Key) Bool :=
    if done then .ok false
    else if instead then .ok true
    else if c.substituteHeads.isEmpty && previous.isEmpty then .ok false
    else ((m.byCompensation cut asOf).map Option.isSome).mapError Issue.prior
  -- После полного возмещения учитываем вместе стоимость и погасивший её платёж.
  -- Подтверждённая передача исключает стоимость и при споре о компенсации.
  if withValue.toOption != some false then
    if (← r.conveyance ref c.right c.arose cut asOf true) != some .alreadyDelivered then
      if ← withValue then return ← award f
  if !previous.isEmpty then throw (.damages .incompatibleCredit)
  if c.substituteHeads.isEmpty then return ← award f
  award (c.independentFile ref)

/-- Если в деле заявлены только самостоятельные потери, реестр передаёт
денежному расчёту все позиции и платежи этого дела. -/
theorem Roster.money_independent [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) (pay : K → Nat → B)
    (unique : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (fileComplete : c.matter.file.completeThrough.before cut = false)
    (breach : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (choice : c.damagesInstead = none) (heads : c.substituteHeads = [])
    (payments : c.substitutePayments = []) :
    r.money c.matter.file.ref cut seen pay =
      (PenaltyRecovery.award c.matter.file c.matter.breach c.matter.sanction c.matter.lossRule
        (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages := by
  have noReceipts (xs : List (Receipt K P)) : xs.filter (fun _ => false) = [] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [List.filter] using ih
  simp [noReceipts,Roster.money,Roster.findClaim,Claim.wantsMoney,unique,debtor,clock,complete,fileComplete,
    breach,contract,duty,choice,heads,payments,List.contains,List.elem,List.isEmpty,
    pure,Except.pure,bind,Except.bind,Except.toOption]
  split <;> exact Eq.symm (by assumption)

theorem Roster.money_without_value [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) (pay : K → Nat → B)
    (unique : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (fileComplete : c.matter.file.completeThrough.before cut = false)
    (breach : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (choice : c.damagesInstead = none) (marked : c.substituteHeads.isEmpty = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (pending : c.matter.performance.obligation.history = .pending)
    (retained : c.matter.byCompensation cut seen = .ok none)
    (unpaid : (c.matter.file.receipts.filter (fun row => row.ref == c.matter.file.ref &&
      !cut.before row.when && row.credit == .paidDamages && row.amount > 0 &&
      c.substitutePayments.contains row.id)).isEmpty = true) :
    r.money c.matter.file.ref cut seen pay =
      (PenaltyRecovery.award (c.independentFile c.matter.file.ref) c.matter.breach
        c.matter.sanction c.matter.lossRule (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩)
        cut seen pay).mapError Issue.damages := by
  simp [Roster.money,Roster.findClaim,Claim.wantsMoney,unique,debtor,clock,complete,fileComplete,
    breach,contract,duty,choice,marked,heads,pending,retained,unpaid,
    pure,Except.pure,bind,Except.bind,Except.toOption,Except.map,Except.mapError]

theorem Roster.money_reorder [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (rows : List (Claim K P A)) (ref : Ref K P) (cut seen : Moment) (pay : K → Nat → B)
    (same : ∀ c, c ∈ rows ↔ c ∈ r.claims)
    (counts : ∀ p : Claim K P A → Bool, (rows.filter p).length = (r.claims.filter p).length) :
    ({r with claims := rows}).money ref cut seen pay = r.money ref cut seen pay := by
  unfold Roster.money
  rw [r.findClaim_reorder rows ref same counts]
  rfl

/-- Изменение реестра других требований сохраняет денежный расчёт,
включая его ошибки, при том же наборе записей по запросу. -/
theorem Roster.money_other_claims [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (rows : List (Claim K P A)) (ref : Ref K P) (cut seen : Moment) (pay : K → Nat → B)
    (same : ({r with claims := rows}).claimRecords ref = r.claimRecords ref) :
    ({r with claims := rows}).money ref cut seen pay = r.money ref cut seen pay := by
  unfold Roster.money Roster.findClaim
  rw [same]
  rfl

/-- Если по требованию установлено препятствие, записи о других притязаниях
не меняют решение о выдаче вещи, в том числе при уже состоявшейся передаче. -/
theorem Roster.assess_other_claims_obstacle [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (rows : List (Claim K P A)) (c : Claim K P A)
    (give : Right → K → Option A) (cut seen : Moment) (status : Outcome P)
    (unique : r.claimRecords c.matter.file.ref = [c])
    (same : ({r with claims := rows}).claimRecords c.matter.file.ref = [c])
    (debtor : c.matter.file.ref.debtor = r.debtor)
    (obstacle : c.obstacle give cut seen = .ok (some status)) :
    ({r with claims := rows}).assess c.matter.file.ref give cut seen =
      r.assess c.matter.file.ref give cut seen := by
  have transfer : ({r with claims := rows}).conveyance c.matter.file.ref c.right c.arose cut seen =
      r.conveyance c.matter.file.ref c.right c.arose cut seen := rfl
  simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,unique,same,debtor,obstacle,
    transfer,pure,Except.pure,bind,Except.bind]
  cases seen.before cut <;> cases r.completeThrough.before cut <;> by_cases status = .damagesChosen <;> simp_all
  cases r.conveyance c.matter.file.ref c.right c.arose cut seen with
  | error => rfl
  | ok v => by_cases v = some (.alreadyDelivered : Outcome P) <;> simp_all

/-- По выбранным убыткам требуется проверить состоявшуюся передачу.
Прочие установленные препятствия сами определяют исход по вещи. -/
theorem Roster.assess_settled_obstacle [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A)
    (cut seen : Moment) (status : Outcome P)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (unique : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (obstacle : c.obstacle give cut seen = .ok (some status)) (ordinary : status ≠ .damagesChosen) :
    r.assess c.matter.file.ref give cut seen = .ok status := by
  simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,unique,debtor,obstacle,
    ordinary,pure,Except.pure,bind,Except.bind]

/-- В истории передачи проверяется исполнение именно этого требования.
Ошибки доказательств и несовместимые записи не подтверждают условие. -/
def Roster.noDelivery [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) : Prop :=
  ∀ only : Bool, ∃ status, r.conveyance c.matter.file.ref c.right c.arose cut seen only = .ok status ∧
    status ≠ some .alreadyDelivered

theorem Roster.noDelivery_initial [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) (held : r.initial = .debtor) (unchanged : r.changes = []) :
    r.noDelivery c cut seen := by
  intro only
  refine ⟨none,?_,by simp⟩
  simp [Roster.conveyance,unchanged,held,List.forIn,List.forIn.loop,pure,Except.pure,bind,Except.bind]

def Roster.deliveryReview [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) :=
  r.conveyance c.matter.file.ref c.right c.arose cut seen false

/-- Проверка исполнения по данному договору завершена. Общий журнал
может содержать пробел, но не подтверждение исполнения этого договора. -/
def Roster.unfulfilledForMoney [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) : Prop :=
  r.deliveryReview c cut seen ≠ .ok (some .alreadyDelivered) ∧
  ∃ status, r.conveyance c.matter.file.ref c.right c.arose cut seen true = .ok status ∧
    status ≠ some .alreadyDelivered

/-- При выборе замещения сначала проверяется исполнение именно по
этому договору. При передаче вещи выделяются самостоятельные потери. -/
def Roster.electedFile [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) : Except (Issue K) (File K P) := do
  let ref := c.matter.file.ref
  let status ← r.conveyance ref c.right c.arose cut seen true
  if status != some .alreadyDelivered then return c.matter.file
  let previous := c.matter.file.receipts.filter (fun row => row.ref == ref && !cut.before row.when &&
    row.credit == .paidDamages && row.amount > 0 && c.substitutePayments.contains row.id)
  if !previous.isEmpty then throw (.damages .incompatibleCredit)
  if c.substituteHeads.isEmpty then return c.matter.file
  return c.independentFile ref

def Roster.electedDecision [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) :=
  (r.deliveryReview c cut seen).map fun status =>
    if status == some .alreadyDelivered then (Outcome.alreadyDelivered : Outcome P) else .damagesChosen

theorem Roster.elected_outcomes [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A) (act : A)
    (cut seen effective proof : Moment) (pay : K → Nat → B)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (scope : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
      c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (pending : c.matter.performance.obligation.history = .pending)
    (occurred : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (applies : c.applicable.atTime seen = some true) (file : c.matter.file.completeThrough.before cut = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩)
    (timely : cut.before effective = false) (afterBreach : effective.before c.matter.file.ref.occurred = false)
    (dated : proof.before effective = false) (known : seen.before proof = false) :
    r.assess c.matter.file.ref give cut seen = r.electedDecision c cut seen ∧
      ¬ r.MayObtain c give cut seen ∧
      r.money c.matter.file.ref cut seen pay =
        ((r.electedFile c cut seen).bind fun f =>
          (PenaltyRecovery.award f c.matter.breach c.matter.sanction c.matter.lossRule
          (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages) := by
  have choice : c.wantsMoney cut seen = .ok true := by
    simp [Claim.wantsMoney,elected,timely,afterBreach,dated,ClaimTransfer.Statutory.Evidence.atTime,known,pure,Except.pure,bind,Except.bind]
  have obstacle : c.obstacle give cut seen = .ok (some .damagesChosen) := by
    simp [Claim.obstacle,action,duty,parties.1,parties.2,content,occurred,Nat.not_lt.mpr due,
      pending,applies,choice,pure,Except.pure,bind,Except.bind]
  have assessed : r.assess c.matter.file.ref give cut seen = r.electedDecision c cut seen := by
    unfold Roster.electedDecision Roster.deliveryReview
    cases transfer : r.conveyance c.matter.file.ref c.right c.arose cut seen false with
    | error e =>
      simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,
        entry,debtor,obstacle,transfer,pure,Except.pure,bind,Except.bind,Except.map]
    | ok status =>
      by_cases done : status = some .alreadyDelivered <;>
        simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,
          entry,debtor,obstacle,transfer,done,pure,Except.pure,bind,Except.bind,Except.map]
  refine ⟨assessed,?_,?_⟩
  · rintro ⟨_,⟨_,yes⟩,_⟩
    rw [assessed] at yes
    unfold Roster.electedDecision at yes
    cases h : r.deliveryReview c cut seen with
    | error => rw [h] at yes; cases yes
    | ok status =>
      rw [h] at yes
      simp only [Except.map] at yes
      split at yes <;> cases yes
  · cases credit : r.conveyance c.matter.file.ref c.right c.arose cut seen true with
    | error =>
      simp [Roster.money,Roster.electedFile,Roster.findClaim,clock,complete,entry,debtor,scope,contract,duty,file,heads,
        choice,applies,pending,credit,pure,Except.pure,bind,Except.bind,Except.toOption]
    | ok status =>
      have identity {X Y : Type} (x : Except X Y) : x.bind (fun y => .ok y) = x := by cases x <;> rfl
      by_cases done : status = some .alreadyDelivered
      · cases previous : (c.matter.file.receipts.filter (fun row => row.ref == c.matter.file.ref &&
          !cut.before row.when && row.credit == .paidDamages && row.amount > 0 &&
          c.substitutePayments.contains row.id)).isEmpty <;>
          cases empty : c.substituteHeads.isEmpty <;>
          simp [Roster.money,Roster.electedFile,Roster.findClaim,clock,complete,entry,debtor,scope,contract,duty,file,heads,
            choice,applies,pending,credit,done,previous,empty,pure,Except.pure,bind,Except.bind,Except.toOption] <;>
          try apply identity
      · simp [Roster.money,Roster.electedFile,Roster.findClaim,clock,complete,entry,debtor,scope,contract,duty,file,heads,
          choice,applies,pending,credit,done,pure,Except.pure,bind,Except.bind,Except.toOption]
        apply identity

theorem Roster.electedFile_source [DecidableEq K] [DecidableEq P] (r : Roster K P A)
    (c : Claim K P A) (cut seen : Moment) (f : File K P) (h : r.electedFile c cut seen = .ok f) :
    f = c.matter.file ∨ f = c.independentFile c.matter.file.ref := by
  unfold Roster.electedFile at h
  cases credit : r.conveyance c.matter.file.ref c.right c.arose cut seen true <;>
    simp [credit,pure,Except.pure,bind,Except.bind] at h
  split at h
  · split at h
    · cases h
    · split at h
      · exact .inl (Except.ok.inj h.symm)
      · exact .inr (Except.ok.inj h.symm)
  · exact .inl (Except.ok.inj h.symm)

theorem Roster.elected_reviewed [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A) (act : A)
    (cut seen effective proof : Moment) (pay : K → Nat → B)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (undelivered : r.unfulfilledForMoney c cut seen)
    (scope : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
      c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (pending : c.matter.performance.obligation.history = .pending)
    (occurred : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (applies : c.applicable.atTime seen = some true) (file : c.matter.file.completeThrough.before cut = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩)
    (timely : cut.before effective = false) (afterBreach : effective.before c.matter.file.ref.occurred = false)
    (dated : proof.before effective = false) (known : seen.before proof = false) :
    r.assess c.matter.file.ref give cut seen = (r.deliveryReview c cut seen).map (fun _ => .damagesChosen) ∧
      ¬ r.MayObtain c give cut seen ∧
      r.money c.matter.file.ref cut seen pay =
        (PenaltyRecovery.award c.matter.file c.matter.breach c.matter.sanction c.matter.lossRule
          (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages := by
  have choice : c.wantsMoney cut seen = .ok true := by
    simp [Claim.wantsMoney,elected,timely,afterBreach,dated,ClaimTransfer.Statutory.Evidence.atTime,known,pure,Except.pure,bind,Except.bind]
  have obstacle : c.obstacle give cut seen = .ok (some .damagesChosen) := by
    simp [Claim.obstacle,action,duty,parties.1,parties.2,content,occurred,Nat.not_lt.mpr due,
      pending,applies,choice,pure,Except.pure,bind,Except.bind]
  obtain ⟨excluded,_,credit,unfulfilled⟩ := undelivered
  have assessed : r.assess c.matter.file.ref give cut seen =
      (r.deliveryReview c cut seen).map (fun _ => .damagesChosen) := by
    unfold Roster.deliveryReview at *
    cases transfer : r.conveyance c.matter.file.ref c.right c.arose cut seen false with
    | error e =>
      simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,
        entry,debtor,obstacle,transfer,pure,Except.pure,bind,Except.bind,Except.map]
    | ok status =>
      have different : status ≠ some .alreadyDelivered := by
        rintro rfl
        exact excluded transfer
      simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,
        entry,debtor,obstacle,transfer,different,pure,Except.pure,bind,Except.bind,Except.map]
  refine ⟨assessed,?_,?_⟩
  · rintro ⟨_,⟨_,yes⟩,_⟩
    rw [assessed] at yes
    cases h : r.deliveryReview c cut seen <;> rw [h] at yes <;> cases yes
  · simp [Roster.money,Roster.findClaim,clock,complete,entry,debtor,scope,contract,duty,file,heads,
      choice,applies,pending,credit,unfulfilled,pure,Except.pure,bind,Except.bind,Except.toOption]
    cases (PenaltyRecovery.award c.matter.file c.matter.breach c.matter.sanction c.matter.lossRule
      (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages <;> rfl

theorem Roster.elected_unfulfilled [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A) (act : A)
    (cut seen effective proof : Moment) (pay : K → Nat → B)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (undelivered : r.noDelivery c cut seen)
    (scope : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
      c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (pending : c.matter.performance.obligation.history = .pending)
    (occurred : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (applies : c.applicable.atTime seen = some true) (file : c.matter.file.completeThrough.before cut = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩)
    (timely : cut.before effective = false) (afterBreach : effective.before c.matter.file.ref.occurred = false)
    (dated : proof.before effective = false) (known : seen.before proof = false) :
    r.assess c.matter.file.ref give cut seen = .ok .damagesChosen ∧
      ¬ r.MayObtain c give cut seen ∧
      r.money c.matter.file.ref cut seen pay =
        (PenaltyRecovery.award c.matter.file c.matter.breach c.matter.sanction c.matter.lossRule
          (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages := by
  obtain ⟨status,read,different⟩ := undelivered false
  have review : r.deliveryReview c cut seen = .ok status := read
  have valid : r.unfulfilledForMoney c cut seen :=
    ⟨fun h => different (Except.ok.inj (review.symm.trans h)),undelivered true⟩
  have result := r.elected_reviewed c give act cut seen effective proof pay clock complete entry debtor
    valid scope contract duty parties action content pending occurred due applies file heads elected timely
    afterBreach dated known
  rw [review] at result
  exact result

/-- При подтверждённом выборе убытков взамен вещи обе операции реестра
учитывают одно волеизъявление. Пока вещь у должника и не передана,
расчёт убытков получает полный файл, включая отмеченные статьи стоимости. -/
theorem Roster.elected_value [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A) (act : A)
    (cut seen effective proof : Moment) (pay : K → Nat → B)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (held : r.initial = .debtor) (unchanged : r.changes = [])
    (scope : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
      c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (pending : c.matter.performance.obligation.history = .pending)
    (occurred : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (applies : c.applicable.atTime seen = some true) (file : c.matter.file.completeThrough.before cut = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩)
    (timely : cut.before effective = false) (afterBreach : effective.before c.matter.file.ref.occurred = false)
    (dated : proof.before effective = false) (known : seen.before proof = false) :
    r.assess c.matter.file.ref give cut seen = .ok .damagesChosen ∧
      ¬ r.MayObtain c give cut seen ∧
      r.money c.matter.file.ref cut seen pay =
        (PenaltyRecovery.award c.matter.file c.matter.breach c.matter.sanction c.matter.lossRule
          (c.matter.lossChoices.getD ⟨c.matter.file.completeThrough,[]⟩) cut seen pay).mapError Issue.damages :=
  r.elected_unfulfilled c give act cut seen effective proof pay clock complete entry debtor
    (r.noDelivery_initial c cut seen held unchanged) scope contract duty parties action content
    pending occurred due applies file heads elected timely afterBreach dated known

/-- На раннем срезе осведомлённости один и тот же недостающий документ
о выборе препятствует решению и о передаче вещи, и о сумме. -/
theorem Roster.election_proof_later [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (r : Roster K P A) (c : Claim K P A) (give : Right → K → Option A) (act : A)
    (cut seen effective proof : Moment) (pay : K → Nat → B)
    (clock : seen.before cut = false) (complete : r.completeThrough.before cut = false)
    (entry : r.claimRecords c.matter.file.ref = [c]) (debtor : c.matter.file.ref.debtor = r.debtor)
    (scope : c.matter.breach.ref = c.matter.file.ref)
    (contract : c.matter.contract = c.matter.file.ref.contract)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (parties : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor ∧
      c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (pending : c.matter.performance.obligation.history = .pending)
    (occurred : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (applies : c.applicable.atTime seen = some true) (file : c.matter.file.completeThrough.before cut = false)
    (heads : c.substituteHeads.any (fun id => !c.matter.file.heads.any (·.id == id)) = false)
    (elected : c.damagesInstead = some ⟨c.matter.file.ref.creditor,effective,.decided true proof⟩)
    (timely : cut.before effective = false) (afterBreach : effective.before c.matter.file.ref.occurred = false)
    (dated : proof.before effective = false) (later : seen.before proof = true) :
    r.assess c.matter.file.ref give cut seen = .error (.proof c.matter.file.ref.duty) ∧
      r.money c.matter.file.ref cut seen pay = .error (.proof c.matter.file.ref.duty) := by
  have choice : c.wantsMoney cut seen = .error (.proof c.matter.file.ref.duty) := by
    simp [Claim.wantsMoney,elected,timely,afterBreach,dated,ClaimTransfer.Statutory.Evidence.atTime,
      later,pure,Except.pure,bind,Except.bind]
  have obstacle : c.obstacle give cut seen = .error (.proof c.matter.file.ref.duty) := by
    simp [Claim.obstacle,action,duty,parties.1,parties.2,content,occurred,Nat.not_lt.mpr due,
      pending,applies,choice,pure,Except.pure,bind,Except.bind]
  constructor
  · simp [Roster.assess,Roster.assessUsing,Roster.prepareAssessment,Roster.findClaim,clock,complete,
      entry,debtor,obstacle,pure,Except.pure,bind,Except.bind]
  · simp [Roster.money,Roster.findClaim,clock,complete,entry,debtor,scope,contract,duty,file,heads,
      choice,pure,Except.pure,bind,Except.bind]

theorem Claim.obstacle_of_release [DecidableEq K] [DecidableEq P] [DecidableEq A]
    (c : Claim K P A) (give : Right → K → Option A) (act : A) (cut known : Moment)
    (action : give c.right c.thing = some act) (content : c.matter.performance.obligation.duty.content = .perform act)
    (duty : c.matter.principalDuty = c.matter.file.ref.duty)
    (db : c.matter.performance.obligation.duty.debtor = c.matter.file.ref.debtor)
    (cr : c.matter.performance.obligation.duty.creditor = c.matter.file.ref.creditor)
    (started : cut.before c.matter.file.ref.occurred = false) (due : c.matter.performance.obligation.dueDay ≤ cut.day)
    (pending : c.matter.performance.obligation.history = .pending) (applies : c.applicable.atTime known = some true)
    (noElection : c.damagesInstead = none) (date : c.matter.performance.asOf = cut.day)
    (released : c.matter.status cut known = .ok (.released reason)) :
    c.obstacle give cut known = .ok (some .released) := by
  have current : {c.matter.performance with asOf := cut.day} = c.matter.performance := by rw [← date]
  have key : (c.matter.principalDuty != c.matter.file.ref.duty) = false := by simp [duty]
  simp [Claim.obstacle,action,key,db,cr,content,started,Nat.not_lt.mpr due,pending,applies,
    Claim.wantsMoney,noElection,current,released,bind,Except.bind,pure,Except.pure,Except.mapError]

end Obligations.Damages.IndividualDelivery
