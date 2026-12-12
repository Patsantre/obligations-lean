import Obligations.SubsidiaryClaim
import Obligations.ThirdPartyPayment
import Obligations.PerformanceAfterLiability
import Obligations.Responsibility

/-! Сарбаш, гл. 5, §§ 14–15, с. 295–302. Один предмет исполнения либо
делимый долг с погашением старшей части. Денежные единицы нумеруются от нуля.
Момент возникновения просрочки и момент исследования доказательств различны. -/
namespace Obligations.Delay
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Damages
open Subsidiary (Portion)
variable {Key Party Act : Type}

inductive Side where | beforeEvent | atEvent deriving DecidableEq

def Side.reached (s : Side) (cut event : Moment) : Bool :=
  match s with | .beforeEvent => event.before cut | .atEvent => !cut.before event

structure Entry where
  when : Moment
  amount : Nat
  deriving DecidableEq

structure Schedule (Key Party : Type) where
  /-- Эпизод, по которому проверяется просрочка. Само наличие записи
  не устанавливает юридическую просрочку. -/
  ref : Ref Key Party
  opens : Moment
  units : Nat
  due : List Entry
  paid : List Entry
  completeThrough : Moment

def Schedule.ofInstallments (contract episode : Key) (debt : Security.Installments Key Party)
    (firstLate : Nat) (complete : Moment) : Schedule Key Party :=
  ⟨⟨contract,debt.id,episode,debt.debtor,debt.creditor,⟨firstLate,0⟩⟩,⟨debt.openedOn,0⟩,debt.principal,
    debt.schedule.map (fun x => ⟨⟨x.day+1,0⟩,x.amount⟩),
    debt.payments.map (fun x => ⟨⟨x.day,24⟩,x.amount⟩),complete⟩

def Schedule.ofDatedDuty (contract duty episode : Key) (d : DatedDuty Party Act)
    (opens complete : Moment) (performanceOrder := 24) : Schedule Key Party :=
  let start : Moment := ⟨d.dueDay+1,0⟩
  let paid := match d.history with
    | .pending => [] | .fulfilled e => [⟨⟨e.day,performanceOrder⟩,1⟩]
  ⟨⟨contract,duty,episode,d.duty.debtor,d.duty.creditor,start⟩,opens,1,[⟨start,1⟩],paid,complete⟩

private def total (entries : List Entry) (s : Side) (cut : Moment) :=
  entries.foldl (fun n x => if s.reached cut x.when then n+x.amount else n) 0

/-- Остаток всей обязанности и часть, срок которой истёк. -/
def Schedule.portions (b : Schedule Key Party) (s : Side) (cut : Moment) : Portion × Portion :=
  let lo := min b.units (total b.paid s cut)
  let stock := if s.reached cut b.opens then b.units else 0
  let past := min stock (total b.due s cut)
  (⟨lo,max lo stock⟩,⟨lo,max lo past⟩)

inductive Source (Key : Type) where
  | statute (id : Key) | legalAct (id : Key) | agreement (id : Key) | custom (id : Key) | nature
  deriving DecidableEq

inductive Reception (Key Party : Type) where
  | creditor
  | representative (person : Party) (basis : Source Key) (authority : Evidence)
  deriving DecidableEq

inductive Paper where
  | receipt (requested refused equivalentGiven : Evidence)
  | debtInstrument (issued returnPossible refusedReturn refusedNotation : Evidence)
  deriving DecidableEq

inductive Ground (Key Party : Type) where
  | refusedTender (proper refused : Evidence)
  | thirdPartyTender (byParty : Party) (offer : ThirdPartyPayment.Offer313) (tendered refused : Evidence)
  | missingAct (source : Source Key) (dueAndNecessary omitted : Evidence)
  | paper (document : Paper)
  deriving DecidableEq

def together (xs : List (Option Bool)) : Option Bool :=
  if some false ∈ xs then some false else if none ∈ xs then none else some true

private def either (a b : Option Bool) :=
  if a == some true || b == some true then some true else if a.isNone || b.isNone then none else some false

def Ground.proved [DecidableEq Party] (g : Ground Key Party) (debtor creditor : Party) (known : Moment) : Option Bool :=
  let test := fun (e : Evidence) => e.atTime known
  match g with
  | .refusedTender proper refused => together [test proper,test refused]
  | .thirdPartyTender actor offer tendered refused =>
    together [some (actor != debtor && actor != creditor && offer.creditorInDefault true),test tendered,test refused]
  | .missingAct _ due omitted => together [test due,test omitted]
  | .paper (.receipt requested refused equivalent) =>
    together [test requested,test refused,(test equivalent).map (!·)]
  | .paper (.debtInstrument issued possible refused refusedNotation) =>
    together [test issued,either (together [test possible,test refused])
      (together [(test possible).map (!·),test refusedNotation])]

structure Barrier (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  actor : Party
  receivesAs : Reception Key Party
  part : Portion
  starts : Moment
  established : Evidence
  /-- Время устранения препятствия и доказанность его устранения. -/
  ends : Option (Moment × Evidence)
  ground : Ground Key Party
  /-- Мог ли должник исполнить в отсутствие нарушения кредитора. При изменении
  готовности данное состояние описывается отдельными интервалами. -/
  otherwiseAble : Evidence
  /-- Фактическая причинная связь с задержкой, включая правомерное
  удержание исполнения до оформления документов. -/
  preventsPerformance : Evidence
  /-- Иные независимо достаточные способы устранить то же препятствие. -/
  otherEnds : List (Moment × Evidence) := []
  deriving DecidableEq

def Barrier.endings (b : Barrier Key Party) := b.ends.toList ++ b.otherEnds

def Barrier.status [DecidableEq Party] (b : Barrier Key Party) (s : Side) (cut known : Moment) : Option Bool :=
  if !s.reached cut b.starts then some false else
  let active := together (b.endings.map (fun (t,e) =>
    if s.reached cut t then (e.atTime known).map (!·) else some true))
  let authority := match b.receivesAs with
    | .creditor => some (b.actor == b.ref.creditor)
    | .representative person _ proof => together [some (b.actor == person && person != b.ref.debtor),proof.atTime known]
  together [active,b.established.atTime known,authority,b.otherwiseAble.atTime known,
    b.ground.proved b.ref.debtor b.ref.creditor known]

inductive EndReason where | impossibleInKind | effectiveRefusal | performance | otherDischarge deriving DecidableEq

/-- Событие, после которого кредитор утрачивает требование исполнения
в указанной части. Поле reason отличает исполнение от других оснований.
Возмещение убытков учитывается отдельно. -/
structure EndOfPerformance (Key Party : Type) where
  ref : Ref Key Party
  id : Key
  when : Moment
  part : Portion
  reason : EndReason
  established : Evidence
  deriving DecidableEq

/-- Установленный период, пока определённая часть предоставления выбыла
из обязательства. При восстановлении прежние исполнения сохраняются. -/
structure Interruption (Key : Type) where
  id : Key
  part : Portion
  starts : Moment
  resumes : Option Moment
  /-- Установлено исключение, окончательно препятствующее восстановлению. -/
  revivalExcluded : Bool := false
  deriving DecidableEq

def Interruption.active (x : Interruption Key) (time : Moment) (side : Side) :=
  side.reached time x.starts && !x.resumes.any (side.reached time)

structure Case (Key Party : Type) where
  schedule : Schedule Key Party
  barriers : List (Barrier Key Party) := []
  ends : List (EndOfPerformance Key Party) := []
  interruptions : List (Interruption Key) := []

structure Bounds where
  certain : Nat
  possible : Nat
  deriving DecidableEq

def Bounds.exact (b : Bounds) : Option Nat := if b.certain == b.possible then some b.certain else none

structure Position where
  outstanding : Nat
  pastDue : Nat
  /-- Часть остатка, в отношении которой просрочил кредитор (ст. 406). -/
  creditorDefault : Bounds
  /-- Та же оценка в пределах просроченной по графику суммы. -/
  interestExcluded : Bounds
  /-- После исключения причинённых кредитором интервалов по п. 3 ст. 405. -/
  debtorDelay : Bounds
  deriving DecidableEq

private def intersect (a b : Portion) : Portion := ⟨max a.lo b.lo,min a.hi b.hi⟩
private def size (p : Portion) := p.hi-p.lo

def orderedInsert (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: orderedInsert before x ys

/-- Платёж без специального назначения идёт на старшие непогашенные единицы.
Прекращённую ранее часть пропускаем. Порядок операций с одной отметкой
проверяется в обоих вариантах, если от него может зависеть остаток. -/
private def frontier [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (ends : List (EndOfPerformance Key Party)) (side : Side) (cut : Moment) (endsFirst : Bool) : Nat := Id.run do
  let b := c.schedule
  let mut lo := 0
  let payments := (b.paid.filter (fun x => x.amount > 0 && side.reached cut x.when)).foldr
    (orderedInsert (fun x y => x.when.before y.when)) []
  for pay in payments do
    let exempt := (ends.filter (fun e => e.when.before pay.when || (endsFirst && e.when == pay.when))).map (·.part)
    if exempt.isEmpty then lo := min b.units (lo+pay.amount)
    else
      let p : Portion := ⟨lo,b.units⟩
      let live := (p.pieces exempt (fun i => !exempt.any (·.has i))).foldr
        (orderedInsert (fun x y => x.lo < y.lo)) []
      let mut amount := pay.amount
      for q in live do
        if amount == 0 then break
        let take := min amount (size q)
        lo := q.lo+take
        amount := amount-take
  return lo

/-- При восстановлении на прежнем месте может снова появиться непогашенная
часть. Поэтому каждое исполнение сохраняет именно те единицы, на которые
оно пришлось в день предоставления. -/
private def creditedParts [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (ends : List (EndOfPerformance Key Party)) (cut : Moment) (side eventOrder : Side) :
    Except (Issue Key) (List Portion) := do
  let payments := (c.schedule.paid.filter (fun x => x.amount > 0 && side.reached cut x.when)).foldr
    (orderedInsert (fun x y => x.when.before y.when)) []
  let all : Portion := ⟨0,c.schedule.units⟩
  let mut credited := []
  for pay in payments do
    let allocate := fun (order : Side) => Id.run do
      let closed := (ends.filter (fun e => order.reached pay.when e.when)).map (·.part) ++
        (c.interruptions.filter (·.active pay.when order)).map (·.part) ++ credited
      let live := (all.pieces closed (fun i => !closed.any (·.has i))).foldr
        (orderedInsert (fun x y => x.lo < y.lo)) []
      let mut used := []
      let mut need := pay.amount
      for p in live do
        if need == 0 then break
        let take := min need (size p)
        used := Portion.mk p.lo (p.lo+take) :: used
        need := need-take
      return used
    let applied := allocate eventOrder
    if c.interruptions.any (fun w => w.starts == pay.when || w.resumes == some pay.when) then
      let alternate := allocate (if eventOrder == .atEvent then .beforeEvent else .atEvent)
      let differs := all.pieces (applied ++ alternate) (fun i => applied.any (·.has i) != alternate.any (·.has i))
      if !differs.isEmpty then throw .chronology
    credited := applied ++ credited
  return credited

def Case.confirmedAt (c : Case Key Party) (cut seen : Moment) (side : Side)
    (e : EndOfPerformance Key Party) : Prop :=
  e.ref = c.schedule.ref ∧ side.reached cut e.when = true ∧ e.established.atTime seen = some true

def Case.classifyEnds [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (cut seen : Moment) (side : Side) :
    (todo confirmed uncertain : List (EndOfPerformance Key Party)) →
    (∀ e ∈ c.ends, c.confirmedAt cut seen side e → e ∈ todo ∨ e ∈ confirmed) →
    Except (Issue Key) {lists : List (EndOfPerformance Key Party) × List (EndOfPerformance Key Party) //
      ∀ e ∈ c.ends, c.confirmedAt cut seen side e → e ∈ lists.1}
  | [],confirmed,uncertain,all => .ok ⟨(confirmed,uncertain),fun e mem yes => by simpa using all e mem yes⟩
  | e :: tail,confirmed,uncertain,all => do
    have advance (skip : ¬ c.confirmedAt cut seen side e) :
        ∀ x ∈ c.ends, c.confirmedAt cut seen side x → x ∈ tail ∨ x ∈ confirmed := by
      intro x mem yes
      rcases all x mem yes with next | old
      · rcases List.mem_cons.mp next with rfl | rest
        · exact False.elim (skip yes)
        · exact .inl rest
      · exact .inr old
    if skipped : e.ref != c.schedule.ref || !side.reached cut e.when then
      return ← c.classifyEnds cut seen side tail confirmed uncertain (advance (by
        intro h; simp [h.1,h.2.1] at skipped))
    if e.part.hi < e.part.lo || e.part.hi > c.schedule.units then throw .scope
    if c.ends.any (fun y => y.ref == e.ref && y.id == e.id && side.reached cut y.when && y != e) then
      throw (.conflictingEntry e.id)
    match known : e.established.atTime seen with
    | some true =>
      c.classifyEnds cut seen side tail (e :: confirmed) uncertain (by
        intro x mem yes
        rcases all x mem yes with next | old
        · rcases List.mem_cons.mp next with rfl | rest
          · exact .inr (.head _)
          · exact .inl rest
        · exact .inr (List.mem_cons_of_mem _ old))
    | some false => c.classifyEnds cut seen side tail confirmed uncertain (advance (by
        intro h; rw [h.2.2] at known; contradiction))
    | none => c.classifyEnds cut seen side tail confirmed (e :: uncertain) (advance (by
        intro h; rw [h.2.2] at known; contradiction))

def Case.Accounted (c : Case Key Party) (part : Portion) (cut seen : Moment) (side : Side) (v : Position) : Prop :=
  ∃ stock : Portion, ∃ ended : List Portion, part.lo ≤ stock.lo ∧ stock.hi ≤ part.hi ∧
    v.outstanding = stock.hi-stock.lo-stock.covered ended ∧
    ∀ e ∈ c.ends, c.confirmedAt cut seen side e → e.part ∈ ended

def Case.accountedPosition [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (part : Portion) (cut asOf : Moment) (side := Side.atEvent)
    (includeRestorable := false) : Except (Issue Key) {v : Position // v.outstanding ≤ part.hi - part.lo ∧
      c.Accounted part cut asOf side v} := do
  let b := c.schedule
  if asOf.before cut then throw .chronology
  if b.completeThrough.before cut then throw .incomplete
  if part.hi < part.lo || part.hi > b.units then throw .scope
  let hasWindows := !c.interruptions.isEmpty
  let basis := if hasWindows then {b with paid := []} else b
  let (allUnits,dueUnits) := basis.portions side cut
  let stock := intersect part allUnits
  let due := intersect part dueUnits
  let lists ← c.classifyEnds cut asOf side c.ends [] [] (fun _ mem _ => .inl mem)
  let confirmed := lists.val.1
  let uncertainEnds := lists.val.2
  let mut parts : {xs : List Portion // ∀ e ∈ c.ends, c.confirmedAt cut asOf side e → e.part ∈ xs} :=
    ⟨confirmed.map (·.part),fun e mem yes => List.mem_map.mpr ⟨e,lists.property e mem yes,rfl⟩⟩
  if hasWindows then
    for w in c.interruptions do
      if w.part.hi < w.part.lo || w.part.hi > b.units || w.starts.before b.opens ||
          w.resumes.any (·.before w.starts) then throw .scope
      if c.interruptions.any (fun v => v.id == w.id && v != w) then throw (.conflictingEntry w.id)
      for e in c.ends do
        if e.ref != b.ref || e.reason != .performance || !side.reached cut e.when ||
            size (intersect w.part e.part) == 0 || e.established.atTime asOf == some false then continue
        if w.active e.when .atEvent != w.active e.when .beforeEvent then throw .chronology
        if !w.active e.when .atEvent then continue
        match e.established.atTime asOf with
        | some true => throw (.conflictingEntry e.id)
        | none => throw (.factNeeded e.id)
        | some false => pure ()
    -- Для гибели вещи проверяем также временно выбывшие единицы. Платежи
    -- и поставки по-прежнему распределяются с учётом запретов на их даты.
    let unavailable := (c.interruptions.filter (fun w =>
      w.active cut side && (!includeRestorable || w.revivalExcluded))).map (·.part)
    let payments ← creditedParts c confirmed cut side .beforeEvent
    parts := ⟨parts.val ++ unavailable ++ payments,fun e mem yes =>
      List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ (parts.property e mem yes))⟩
    let possible := confirmed ++ uncertainEnds
    let upper := possible.map (·.part) ++ unavailable ++ (← creditedParts c possible cut side .atEvent)
    let regions := c.barriers.filter (·.ref == b.ref)
    for region in [stock,due] ++ regions.bind (fun x => [intersect stock x.part,intersect due x.part]) do
      if region.covered upper != region.covered parts.val then
        if let e :: _ := uncertainEnds then throw (.factNeeded e.id)
        throw .chronology
  else if !(confirmed.isEmpty && uncertainEnds.isEmpty) then
    let low := frontier c confirmed side cut false
    parts := ⟨⟨0,low⟩ :: parts.val,fun e mem yes => List.mem_cons_of_mem _ (parts.property e mem yes)⟩
    let possible := confirmed ++ uncertainEnds
    let high := frontier c possible side cut true
    let upper := (⟨0,high⟩ : Portion) :: possible.map (·.part)
    if stock.covered upper != stock.covered parts.val then
      if let e :: _ := uncertainEnds then throw (.factNeeded e.id)
      throw .chronology
  let ended := parts.val
  let remaining := fun (p : Portion) => size p-p.covered ended
  let covered := fun (p : Portion) (xs : List Portion) => p.covered (ended ++ xs) - p.covered ended
  let mut credit := []
  let mut maybeCredit := []
  let mut stopped := []
  let mut maybeStopped := []
  for x in c.barriers do
    if x.ref != b.ref || !side.reached cut x.starts then continue
    if x.part.hi < x.part.lo || x.part.hi > b.units then throw .scope
    if size (intersect x.part stock) == 0 then continue
    if c.barriers.any (fun y => y.ref == b.ref && y.id == x.id && side.reached cut y.starts && y != x) then
      throw (.conflictingEntry x.id)
    if x.endings.any (fun e => e.1.before x.starts) then throw .chronology
    let status := x.status side cut asOf
    if status == some true then credit := x.part :: credit
    if status != some false then maybeCredit := x.part :: maybeCredit
    let prevented := together [status,x.preventsPerformance.atTime asOf]
    if prevented == some true then stopped := x.part :: stopped
    if prevented != some false then maybeStopped := x.part :: maybeStopped
  have within : remaining stock ≤ part.hi - part.lo := by
    dsimp [remaining,stock,size,intersect]
    omega
  return ⟨⟨remaining stock,remaining due,⟨covered stock credit,covered stock maybeCredit⟩,
    ⟨covered due credit,covered due maybeCredit⟩,⟨remaining due-covered due maybeStopped,remaining due-covered due stopped⟩⟩,within,stock,ended,Nat.le_max_left _ _,Nat.min_le_left _ _,rfl,parts.property⟩

def Case.boundedPosition [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (part : Portion) (cut asOf : Moment) (side := Side.atEvent)
    (includeRestorable := false) : Except (Issue Key) {v : Position // v.outstanding ≤ part.hi - part.lo} :=
  (c.accountedPosition part cut asOf side includeRestorable).map (fun v => ⟨v.val,v.property.1⟩)

def Case.position [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (part : Portion) (cut asOf : Moment) (side := Side.atEvent)
    (includeRestorable := false) : Except (Issue Key) Position :=
  (c.boundedPosition part cut asOf side includeRestorable).map Subtype.val

def Case.whole (c : Case Key Party) : Portion := ⟨0,c.schedule.units⟩

/-- В каждом участке открытым остаётся правый конец установленной длины. -/
def liveSuffixes (read : Portion → Except E Nat) : List Portion → List Portion → Except E (List Portion)
  | [],acc => .ok acc
  | q :: qs,acc => do
    let n ← read q
    let next := if n > 0 then orderedInsert (fun x y => x.lo < y.lo) ⟨q.hi-n,q.hi⟩ acc else acc
    liveSuffixes read qs next

def mergeAdjacent : List Portion → List Portion → List Portion
  | [],acc => acc.reverse
  | q :: qs,acc => match acc with
    | [] => mergeAdjacent qs [q]
    | h :: tail => mergeAdjacent qs (if h.hi == q.lo then ⟨h.lo,q.hi⟩ :: tail else q :: acc)

/-- Точные непогашенные части, в порядке от старшей к младшей. Между
границами адресных прекращений платёж из графика погашает начальный отрезок.
Число проверок зависит от количества событий, а не от номинала долга. -/
def Case.openParts [DecidableEq Key] [DecidableEq Party] (c : Case Key Party) (p : Portion)
    (cut asOf : Moment) (side := Side.atEvent) (includeRestorable := false) : Except (Issue Key) (List Portion) := do
  let _ ← c.position p cut asOf side includeRestorable
  let cuts := (c.ends.filter (fun e => e.ref == c.schedule.ref && side.reached cut e.when)).map (·.part) ++
    c.interruptions.map (·.part)
  let live ← liveSuffixes (fun q => (c.position q cut asOf side includeRestorable).map Position.outstanding)
    (p.pieces cuts (fun _ => true)) []
  return mergeAdjacent live []

theorem unableDespiteCreditor [DecidableEq Party] (b : Barrier Key Party) (side : Side)
    (cut known : Moment) (unable : b.otherwiseAble.atTime known = some false) :
    b.status side cut known = some false := by
  simp [Barrier.status,unable,together]

end Obligations.Delay
