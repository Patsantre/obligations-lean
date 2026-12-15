import Obligations.TransferredPrincipal
import Obligations.AssignmentWarranty

/-! Сарбаш, гл. 6, § 6, с. 320–322. Одно заявление против приобретателя
делимого денежного требования с единым сроком. Книга главы 4 задаёт переходы,
принадлежность долей и исполнение, признанное надлежащим. -/
namespace Obligations.AssignedSetoff
open Surety (Moment)
open Discharge (Target Extent Book)
open Subsidiary (Portion)
open ClaimTransfer (Series)
variable {Party : Type}

inductive Reading where
  /-- Пояснение автора на с. 321. Основание предшествует уведомлению. -/
  | sarbash2016
  /-- Реконструкция формулы «к моменту» на с. 322 с допуском равенства. -/
  | inclusive322
  /-- Отдельный вариант с учётом последующей практики. -/
  | plenum54
  deriving DecidableEq

/-- Установлено ли, что специальная норма о досрочном зачёте действует
и против приобретателя. Для обычного срочного требования это не требуется. -/
inductive EarlyScope where | unresolved | originalOnly | includesAssignee deriving DecidableEq

abbrev Case := ClaimTransfer.Principal

/-- Юридическое основание указано для индивидуализированного встречного долга.
Само требование может возникнуть позднее. Его дату даёт исходная книга. -/
structure Basis (Party : Type) where
  id : String
  counter : Target String Party
  arisen : Moment
  established : Bool := true

inductive Issue where
  | transfer (why : ClaimTransfer.Issue)
  | history (why : Damages.Issue String)
  | notice (why : ClaimTransfer.Defences.Problem)
  | scope | earlySetoffScope
  deriving DecidableEq

/-- Количество старших единиц, которыми должник вправе распорядиться к
моменту заявления при конкретной дате сообщения об уступке. -/
def eligible (reading : Reading) (n : Setoff.Notice Party) (d : Discharge.Duty String Party)
    (basis delivered : Moment) (boundary : Option Moment) : Except Issue Nat := do
  let schedule := d.case.schedule
  if delivered.before basis || !ClaimTransfer.Defences.survives basis boundary ||
      (reading == .sarbash2016 && boundary.any (fun t => !basis.before t)) ||
      (reading != .plenum54 && !ClaimTransfer.Defences.survives schedule.opens boundary) then return 0
  match n.active.term with
  | .onDemand _ | .noDeadline _ => return schedule.units
  | .dated _ | .installments .. =>
    let parts ← (n.activeCalendar d).mapError Issue.history
    return parts.foldl (fun amount p =>
      if !delivered.before p.when && (reading == .plenum54 || !boundary.any (fun t => !p.when.before t))
      then amount+p.amount else amount) 0

def intersect (a b : Portion) : Portion :=
  let lo := max a.lo b.lo
  ⟨lo,max lo (min a.hi b.hi)⟩

/-- Часть встречного требования, одновременно охваченная заявлением
и доступная по сроку и дате уведомления об уступке. -/
def activePortion (asked : Portion) (amount : Nat) := intersect asked ⟨0,amount⟩

/-- Проводки по зафиксированной версии получения сообщения об уступке. -/
def postAtBoundary [DecidableEq Party] (book : Book String Party) (holder : Party)
    (unchanged : Setoff.Result Party) (asked assigned : Portion) (reading : Reading)
    (notice : Setoff.Notice Party) (counter : Discharge.Duty String Party)
    (basis cut : Moment) (boundary : Option Moment) : Except Issue (Setoff.Result Party) := do
  let amount ← eligible reading notice counter basis cut boundary
  let active := activePortion asked amount
  if active.hi == active.lo || assigned.hi == assigned.lo then return unchanged
  let limited := {notice with
    active := {notice.active with extent := .part active}
    passive := {notice.passive with extent := .part assigned}}
  (Setoff.postAssigned book limited holder cut).mapError Issue.history

structure Result (Party : Type) where
  notice : Setoff.Notice Party
  basis : Basis Party
  originalCreditor : Party
  originalDeal : String
  holder : Party
  retained : Nat
  holderBefore : Nat
  ledger : Setoff.Result Party
  withinShare : ledger.applied notice.id ≤ holderBefore

def Result.applied (r : Result Party) := r.ledger.applied r.notice.id

def Result.holderRemaining (r : Result Party) := r.holderBefore-r.applied

/-- Уступленная и оставленная цеденту части вместе теряют ровно ту сумму,
которую общая книга провела по встречному требованию. -/
theorem sharesAfterSetoff (r : Result Party) :
    r.retained + r.holderRemaining + r.applied = r.retained + r.holderBefore := by
  have within : r.applied ≤ r.holderBefore := r.withinShare
  unfold Result.holderRemaining
  omega

/-- Что именно возникло между цедентом и цессионарием, решает модель
ст. 390 по условиям их договора и фактам дела. -/
def postedObjectionEvidence [DecidableEq Party] (ledger : Setoff.Result Party)
    (n : Setoff.Notice Party) (basis : Basis Party) (originalCreditor : Party) (originalDeal : String)
    (w : ClaimTransfer.Warranty.Case String Party Item) (causedByAssignor : Bool) (proved : Moment) :=
  if ledger.applied n.id == 0 || w.deal != originalDeal || proved.before ledger.asOf then none else
  w.objectionEvidence ⟨basis.id,n.passive.target.duty,n.declarant,.original,
    originalCreditor,basis.arisen,none,basis.established⟩ causedByAssignor proved

def Result.objectionEvidence [DecidableEq Party] (r : Result Party)
    (w : ClaimTransfer.Warranty.Case String Party Item) (causedByAssignor : Bool) (proved : Moment) :=
  postedObjectionEvidence r.ledger r.notice r.basis r.originalCreditor r.originalDeal w causedByAssignor proved

/-- Связь между результатом зачёта и состоянием цепочки уступок
на момент получения конкретного заявления. -/
def FromChain [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (n : Setoff.Notice Party)
    (basis : Basis Party) (r : Result Party) : Prop :=
  ∃ cut state, n.delivered = some cut ∧ c.chain.atTime cut = .ok state ∧
    r.notice = n ∧ r.basis = basis ∧ r.originalCreditor = c.chain.base.claim.creditor ∧
    r.originalDeal = c.chain.base.proposal.id ∧ r.holder = state.account.holder ∧
    r.retained = state.account.retained ∧ r.holderBefore = state.account.holderBalance

/-- Запрет относится к активному требованию, независимо от редакции правила
о сроке, объёма уступки и доказательств получения письма. -/
def RespectsBar (n : Setoff.Notice Party) (cut : Moment) (l : Setoff.Result Party) :=
  n.active.limitationExpired.atTime cut = some true → l.entries = []

private theorem emptyAfter {E : Type} {x : Except E (Setoff.Result Party)}
    {l : Setoff.Result Party} {f : E → Issue}
    (empty : x.map Setoff.Result.entries = .ok []) (run : x.mapError f = .ok l) :
    l.entries = [] := by
  cases x with
  | error => contradiction
  | ok r =>
    have eq : r = l := Except.ok.inj run
    exact eq ▸ Except.ok.inj empty

def Lawful [DecidableEq Party] (book : Book String Party) (n : Setoff.Notice Party)
    (cut : Moment) (l : Setoff.Result Party) :=
  RespectsBar n cut l ∧ l.PairedToSource book [n]

private theorem mapped {E : Type} {x : Except E (Setoff.Result Party)}
    {l : Setoff.Result Party} {f : E → Issue} (run : x.mapError f = .ok l) : x = .ok l := by
  cases x <;> simp [Except.mapError] at run ⊢
  exact run

private theorem initial [DecidableEq Party] (book : Book String Party) (n : Setoff.Notice Party)
    (cut : Moment) (l : Setoff.Result Party)
    (run : (Setoff.evaluate (Setoff.sourceBook book [n.id]) [] cut).mapError Issue.history = .ok l) :
    Lawful book n cut l := by
  refine ⟨fun _ => emptyAfter (Setoff.withoutNotice _ _) run,?_⟩
  have pair := Setoff.evaluate_paired _ _ _ _ (mapped run)
  unfold Setoff.Result.PairedToSource at pair ⊢
  change Setoff.PairedRecords (Setoff.sourceBook book [n.id]).records _ _
  have clean (b : Book String Party) : (Setoff.sourceBook b []).records = b.records := by
    change b.records.filter _ = b.records
    generalize b.records = rows
    induction rows with
    | nil => rfl
    | cons x xs ih => cases g : x.ground <;> simp [List.filter,g] at ih ⊢ <;> exact ih
  change Setoff.PairedRecords (Setoff.sourceBook (Setoff.sourceBook book [n.id]) []).records _ _ at pair
  rw [clean] at pair
  exact pair

theorem boundary_bar [DecidableEq Party] (book : Book String Party) (holder : Party)
    (unchanged : Setoff.Result Party) (asked assigned : Portion) (reading : Reading)
    (notice : Setoff.Notice Party) (counter : Discharge.Duty String Party)
    (basis cut : Moment) (boundary : Option Moment) (start : Lawful book notice cut unchanged)
    (l : Setoff.Result Party)
    (run : postAtBoundary book holder unchanged asked assigned reading notice counter basis cut boundary = .ok l) :
    Lawful book notice cut l := by
  unfold postAtBoundary at run
  cases e : eligible reading notice counter basis cut boundary with
  | error err => simp [e,bind,Except.bind] at run
  | ok amount =>
    simp only [e,bind,Except.bind,pure,Except.pure] at run
    split at run
    · have eq : unchanged = l := Except.ok.inj run
      exact eq ▸ start
    · refine ⟨fun expired => ?_,?_⟩
      · apply emptyAfter _ run
        exact Setoff.barredAssigned _ _ _ _ expired
      · have ok := mapped run
        have pair := Setoff.postAssigned_paired _ _ _ _ _ ok
        exact pair

/-- При разрешении вопроса о досрочности и определении частей требований
сохраняются стороны, адресат, дата доставки и доказательства заявления. -/
def limited (n : Setoff.Notice Party) (x y : Portion) : Setoff.Notice Party :=
  {n with active := {n.active with extent := .part x},passive := {n.passive with extent := .part y}}

def Execution [DecidableEq Party] (b : Book String Party) (n : Setoff.Notice Party)
    (holder : Party) (cut : Moment) (l : Setoff.Result Party) :=
  Setoff.evaluate (Setoff.sourceBook b [n.id]) [] cut = .ok l ∨
    n.recipient = holder ∧ ∃ x y,
      Setoff.postAssigned b (limited n x y) holder cut = .ok l ∨
      Setoff.postAssigned b (limited {n with activeEarlyByLaw := none} x y) holder cut = .ok l

def Replayed [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item)
    (other : Book String Party) (n : Setoff.Notice Party) (r : Result Party) (cut : Moment) :=
  ∃ g duty, c.snapshot cut = .ok (g,duty) ∧
    Execution {other with duties := duty :: other.duties} n r.holder cut r.ledger

private theorem tracedBoundary [DecidableEq Party] (b : Book String Party) (holder : Party)
    (unchanged : Setoff.Result Party) (asked assigned : Portion) (reading : Reading)
    (n notice : Setoff.Notice Party) (counter : Discharge.Duty String Party)
    (basis cut : Moment) (boundary : Option Moment) (address : n.recipient = holder)
    (variant : notice = n ∨ notice = {n with activeEarlyByLaw := none})
    (start : Execution b n holder cut unchanged) (l : Setoff.Result Party)
    (run : postAtBoundary b holder unchanged asked assigned reading notice counter basis cut boundary = .ok l) :
    Execution b n holder cut l := by
  unfold postAtBoundary at run
  cases e : eligible reading notice counter basis cut boundary with
  | error err => simp [e,bind,Except.bind] at run
  | ok amount =>
    simp only [e,bind,Except.bind,pure,Except.pure] at run
    split at run
    · have eq : unchanged = l := Except.ok.inj run
      exact eq ▸ start
    · refine Or.inr ⟨address,activePortion asked amount,assigned,?_⟩
      rcases variant with eq | eq <;> subst notice
      · exact Or.inl (mapped run)
      · exact Or.inr (mapped run)

def certified {α : Type} (x : Except Issue α) (p : α → Prop)
    (proof : ∀ v, x = .ok v → p v) : Except Issue {v // p v} :=
  match x with
  | .error e => .error e
  | .ok v => .ok ⟨v,proof v rfl⟩

def Targets [DecidableEq Party] (other : Book String Party) (price : Target String Party)
    (n : Setoff.Notice Party) (l : Setoff.Result Party) :=
  n.passive.target = price ∧
  (l.entries = [] ∨ ∃ d, other.findDuty n.active.target = .ok d)

/-- Любая непустая проводка воспроизводится по заявлению с пассивной
частью внутри доли, полученной из того же снимка цепочки. -/
def WithinGrant [DecidableEq Party] (book : Book String Party) (holder : Party)
    (cut : Moment) (grant : Option ClaimTransfer.GrantedPart) (l : Setoff.Result Party) :=
  l.entries = [] ∨ ∃ (g : ClaimTransfer.GrantedPart) (n : Setoff.Notice Party) (p : Portion), grant = some g ∧ n.passive.extent = Discharge.Extent.part p ∧
    (∀ u, p.has u = true → g.part.has u = true) ∧ Setoff.postAssigned book n holder cut = .ok l

private theorem scopeBoundary [DecidableEq Party] (b : Book String Party) (holder : Party)
    (unchanged : Setoff.Result Party) (asked range : Portion) (reading : Reading)
    (notice : Setoff.Notice Party) (counter : Discharge.Duty String Party)
    (basis cut : Moment) (boundary : Option Moment) (g : ClaimTransfer.GrantedPart)
    (empty : unchanged.entries = []) (l : Setoff.Result Party)
    (run : postAtBoundary b holder unchanged asked (intersect g.part range) reading notice counter
      basis cut boundary = .ok l) : WithinGrant b holder cut (some g) l := by
  unfold postAtBoundary at run
  cases e : eligible reading notice counter basis cut boundary with
  | error err => simp [e,bind,Except.bind] at run
  | ok amount =>
    simp only [e,bind,Except.bind,pure,Except.pure] at run
    split at run
    · cases Except.ok.inj run
      exact .inl empty
    refine .inr ⟨g,limited notice (activePortion asked amount) (intersect g.part range),_,rfl,rfl,?_,mapped run⟩
    intro u hit
    simp [intersect,Portion.has] at hit ⊢
    omega

def GrantTrace [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item)
    (other : Book String Party) (n : Setoff.Notice Party) (r : Result Party) :=
  ∃ cut grant duty, n.delivered = some cut ∧ c.snapshot cut = .ok (grant,duty) ∧
    WithinGrant {other with duties := duty :: other.duties} r.holder cut grant r.ledger

/-- Две даты уведомления требуют совпадения проводок. При невыбранной
трактовке досрочности сопоставляются оба варианта расчёта. -/
def compareDates {Party : Type} {p : Setoff.Result Party → Prop}
    (dates : ClaimTransfer.Defences.NoticeDates)
    (applyAt : Option Moment → Except Issue {l // p l}) : Except Issue {l // p l} := do
  let actual ← applyAt dates.certain
  if dates.earliestPossible != dates.certain then
    let possible ← applyAt dates.earliestPossible
    if possible.val.entries != actual.val.entries then throw (.notice .delivery)
  return actual

def chooseEarly {Party : Type} {p : Setoff.Result Party → Prop}
    (n : Setoff.Notice Party) (earlyScope : EarlyScope)
    (evaluate : (notice : Setoff.Notice Party) →
      (notice = n ∨ notice = {n with activeEarlyByLaw := none}) → Except Issue {l // p l}) :
    Except Issue {l // p l} :=
  let ordinary := {n with activeEarlyByLaw := none}
  match n.activeEarlyByLaw, earlyScope with
  | none, _ | _, .includesAssignee => evaluate n (.inl rfl)
  | _, .originalOnly => evaluate ordinary (.inr rfl)
  | some _, .unresolved =>
    match evaluate n (.inl rfl), evaluate ordinary (.inr rfl) with
    | .ok a, .ok b => if a.val.entries == b.val.entries then pure a else throw .earlySetoffScope
    | .error e, .error f => if e == f then throw e else throw .earlySetoffScope
    | _, _ => throw .earlySetoffScope

def assessAt [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope : EarlyScope) (cut : Moment) (delivered : n.delivered = some cut) :
    Except Issue (Option {r : Result Party // GrantTrace c other n r ∧ Targets other c.price.target n r.ledger ∧ FromChain c n basis r ∧
      ∀ t, n.delivered = some t → Lawful other n t r.ledger ∧ Replayed c other n r t}) := do
  let price := c.price
  let f := c.chain.base
  if bad : !f.claim.monetary || !(price.subject matches .money _) || n.passive.target != price.target ||
      n.passive.term != price.term || n.passive.subject != price.subject || basis.counter != n.active.target ||
      other.duties.any (·.target == price.target) || other.records.any (·.target == price.target) ||
      other.pacts.any (fun p => p.legs.any (·.target == price.target)) then throw .scope
  else
    have passive : n.passive.target = price.target := by
      by_cases eq : n.passive.target = price.target
      · exact eq
      simp [eq] at bad
    let state ← certified ((c.chain.atTime cut).mapError Issue.transfer)
      (fun state => c.chain.atTime cut = .ok state) (by
        intro state run
        cases e : c.chain.atTime cut <;> simp [e,Except.mapError] at run ⊢
        exact run)
    let a := state.val.account
    let saved ← certified ((c.snapshot cut).mapError Issue.transfer)
      (fun part => c.snapshot cut = .ok part) (by
        intro part run
        cases e : c.snapshot cut <;> simp [e,Except.mapError] at run ⊢
        exact run)
    let grant := saved.val.1
    let duty := saved.val.2
    let book := {other with duties := duty :: other.duties}
    -- При пересмотре снимаются старые проводки именно этого заявления,
    -- в том числе если на этот раз основания для зачёта не установлены.
    let unchanged ← certified ((Setoff.evaluate (Setoff.sourceBook book [n.id]) [] cut).mapError Issue.history)
      (fun l => Lawful book n cut l ∧ Execution book n a.holder cut l ∧ l.entries = [])
      (fun l run => ⟨initial book n cut l run,Or.inl (mapped run),emptyAfter (Setoff.withoutNotice _ _) run⟩)
    have nonePosted := unchanged.property.2.2
    let unchanged : {l // Lawful book n cut l ∧ Execution book n a.holder cut l} :=
      ⟨unchanged.val,unchanged.property.1,unchanged.property.2.1⟩
    let result := fun (posted : {l // Lawful book n cut l ∧ Execution book n a.holder cut l})
        (withinPart : WithinGrant book a.holder cut grant posted.val)
        (side : posted.val.entries = [] ∨ ∃ d, other.findDuty n.active.target = .ok d) =>
      let ledger := posted.val
      if h : ledger.applied n.id ≤ a.holderBalance then
        .ok (some ⟨Result.mk n basis f.claim.creditor f.proposal.id a.holder a.retained a.holderBalance ledger h,
          ⟨cut,grant,duty,delivered,saved.property,withinPart⟩,⟨passive,side⟩,⟨cut,state.val,delivered,state.property,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
          fun _ d => Option.some.inj (delivered.symm.trans d) ▸ (And.intro posted.property.1
            (show Replayed c other n _ cut from ⟨grant,duty,saved.property,posted.property.2⟩))⟩)
      else Except.error Issue.scope
    let selected : Option {g // grant = some g} := match grant with
      | none => none
      | some g => some ⟨g,rfl⟩
    let some selectedGrant := selected | return ← result unchanged (.inl nonePosted) (.inl nonePosted)
    let g := selectedGrant.val
    if address : n.recipient = a.holder then
      if !basis.established || n.declarant != f.claim.debtor ||
          n.active.target.debtor != f.claim.creditor || n.active.target.creditor != f.claim.debtor ||
          n.limit == some 0 then return ← result unchanged (.inl nonePosted) (.inl nonePosted)
      -- Остаток вычислен после платежей с отметкой cut. Если спорная доля
      -- закрылась именно в этот момент, очерёдность проверит общая книга зачёта.
      if a.holderBalance == 0 && !duty.case.ends.any (fun e =>
          e.when == cut && e.part.lo < g.part.hi && g.part.lo < e.part.hi) then return ← result unchanged (.inl nonePosted) (.inl nonePosted)
      let found ← certified ((other.findDuty n.active.target).mapError Issue.history)
        (fun d => other.findDuty n.active.target = .ok d) (by
          intro d h
          cases eq : other.findDuty n.active.target <;> simp [eq,Except.mapError] at h ⊢
          exact h)
      let counter := found.val
      if counter.case.schedule.opens.before basis.arisen then throw (.history .chronology)
      if cut.before counter.case.schedule.opens then return ← result unchanged (.inl nonePosted) (.inl nonePosted)
      let asked ← (counter.range n.active.extent).mapError Issue.history
      let range ← (duty.range n.passive.extent).mapError Issue.history
      let assigned := intersect g.part range
      let dates ← (ClaimTransfer.Defences.originalNoticeDates c.chain cut {awareness}).mapError Issue.notice
      let applyAt := fun (notice : Setoff.Notice Party)
          (variant : notice = n ∨ notice = {n with activeEarlyByLaw := none}) boundary =>
        certified (postAtBoundary book a.holder unchanged.val asked assigned reading notice counter
          basis.arisen cut boundary) (fun l => (Lawful book n cut l ∧ Execution book n a.holder cut l) ∧ WithinGrant book a.holder cut (some g) l)
          (fun l run => ⟨⟨by
            rcases variant with eq | eq <;> subst notice
            · exact boundary_bar _ _ _ _ _ _ _ _ _ _ _ unchanged.property.1 l run
            · exact boundary_bar _ _ _ _ _ _ {n with activeEarlyByLaw := none} _ _ _ _
                unchanged.property.1 l run,
            tracedBoundary _ _ _ _ _ _ _ _ _ _ _ _ address variant unchanged.property.2 l run⟩,
            scopeBoundary book a.holder unchanged.val asked range reading notice counter basis.arisen cut boundary g nonePosted l run⟩)
      let ledger ← chooseEarly n earlyScope (fun notice variant =>
        compareDates dates (applyAt notice variant))
      return ← result ⟨ledger.val,ledger.property.1⟩ (by rw [selectedGrant.property]; exact ledger.property.2) (.inr ⟨counter,found.property⟩)
    else return ← result unchanged (.inl nonePosted) (.inl nonePosted)

private def atDelivery {α : Type} (time : Option Moment)
    (f : (cut : Moment) → time = some cut → Except Issue (Option α)) : Except Issue (Option α) :=
  match time with
  | none => .ok none
  | some t => f t rfl

private theorem atDelivery_some {α : Type} (time : Option Moment)
    (f : (cut : Moment) → time = some cut → Except Issue (Option α)) (cut : Moment)
    (h : time = some cut) : atDelivery time f = f cut h := by
  cases h
  rfl

private def assessCertified [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope := EarlyScope.unresolved) :
    Except Issue (Option {r : Result Party // GrantTrace c other n r ∧ Targets other c.price.target n r.ledger ∧ FromChain c n basis r ∧
      ∀ t, n.delivered = some t → Lawful other n t r.ledger ∧ Replayed c other n r t}) := do
  atDelivery n.delivered (assessAt c other basis n reading awareness earlyScope)


/-- Срез на момент доставки одного заявления. Из книги требований берутся
другие обязанности (включая встречную), а выписка по цене строится из той
же истории, в которой проверена принадлежность. Недоставленное заявление
не создаёт события. Последующие заявления оцениваются по их собственным фактам. -/
def assessOn [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading := Reading.sarbash2016)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope := EarlyScope.unresolved) : Except Issue (Option (Result Party)) :=
  (assessCertified c other basis n reading awareness earlyScope).map (Option.map Subtype.val)

theorem assessAt_eq [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item)
    (other : Book String Party) (basis : Basis Party) (n : Setoff.Notice Party)
    (reading : Reading) (awareness) (earlyScope) (cut : Moment)
    (arrived : n.delivered = some cut) :
    assessOn c other basis n reading awareness earlyScope =
      (assessAt c other basis n reading awareness earlyScope cut arrived).map (Option.map Subtype.val) := by
  unfold assessOn assessCertified
  rw [atDelivery_some _ _ cut arrived]

/-- Книга встречных требований не может повторно вводить обязанность по цене,
её проводки или направленные на неё соглашения. -/
def priceCollision [DecidableEq Party] (other : Book String Party) (price : Target String Party) :=
  other.duties.any (·.target == price) || other.records.any (·.target == price) ||
    other.pacts.any (fun p => p.legs.any (·.target == price))

theorem rejectCollision [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item)
    (other : Book String Party) (basis : Basis Party) (n : Setoff.Notice Party)
    (reading : Reading) (awareness) (earlyScope) (cut : Moment)
    (arrived : n.delivered = some cut) (hit : priceCollision other c.price.target = true) :
    assessOn c other basis n reading awareness earlyScope = .error .scope := by
  rw [assessAt_eq _ _ _ _ _ _ _ cut arrived]
  unfold assessAt
  have bad (a : Bool) : (a || other.duties.any (·.target == c.price.target) ||
      other.records.any (·.target == c.price.target) ||
      other.pacts.any (fun p => p.legs.any (·.target == c.price.target))) = true := by
    simpa [priceCollision,Bool.or_assoc] using (show (a || priceCollision other c.price.target) = true by simp [hit])
  simp only [bad,dif_pos]
  rfl

theorem assessed_grant [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assessOn c other basis n reading awareness earlyScope = .ok (some r)) : GrantTrace c other n r := by
  unfold assessOn at run
  cases h : assessCertified c other basis n reading awareness earlyScope with
  | error => simp [h,Except.map] at run
  | ok o =>
    cases o with
    | none => simp [h,Except.map] at run
    | some v =>
      have eq : v.val = r := by simpa [h,Except.map] using run
      exact eq ▸ v.property.1

theorem assessed_targets [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assessOn c other basis n reading awareness earlyScope = .ok (some r)) : Targets other c.price.target n r.ledger := by
  unfold assessOn at run
  cases h : assessCertified c other basis n reading awareness earlyScope with
  | error => simp [h,Except.map] at run
  | ok o =>
    cases o with
    | none => simp [h,Except.map] at run
    | some v =>
      have eq : v.val = r := by simpa [h,Except.map] using run
      exact eq ▸ v.property.2.1

theorem assessed_execution [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assessOn c other basis n reading awareness earlyScope = .ok (some r)) : FromChain c n basis r ∧
      ∀ t, n.delivered = some t → Lawful other n t r.ledger ∧ Replayed c other n r t := by
  unfold assessOn at run
  cases h : assessCertified c other basis n reading awareness earlyScope with
  | error => simp [h,Except.map] at run
  | ok o =>
    cases o with
    | none => simp [h,Except.map] at run
    | some v =>
      have eq : v.val = r := by simpa [h,Except.map] using run
      exact eq ▸ v.property.2.2

theorem assessed_details [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assessOn c other basis n reading awareness earlyScope = .ok (some r)) : FromChain c n basis r ∧
      ∀ t, n.delivered = some t → Lawful other n t r.ledger := by
  obtain ⟨chain,ok⟩ := assessed_execution c other basis n reading awareness earlyScope r run
  exact ⟨chain,fun t d => (ok t d).1⟩

theorem assessed_on [DecidableEq Party] [DecidableEq Item] (c : ClaimTransfer.Denominated Party Item) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assessOn c other basis n reading awareness earlyScope = .ok (some r)) : FromChain c n basis r :=
  (assessed_details c other basis n reading awareness earlyScope r run).1

def FromAccount [DecidableEq Party] (c : Case Party) (n : Setoff.Notice Party)
    (basis : Basis Party) (r : Result Party) : Prop :=
  ∃ cut state, n.delivered = some cut ∧ c.chain.atTime cut = .ok state ∧
    r.notice = n ∧ r.basis = basis ∧ r.originalCreditor = c.chain.base.claim.creditor ∧
    r.originalDeal = c.chain.base.proposal.id ∧ r.holder = state.account.holder ∧
    r.retained = state.account.retained ∧ r.holderBefore = state.account.holderBalance

def assess [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading := Reading.sarbash2016)
    (awareness : List (ClaimTransfer.Defences.Awareness String Party) := [])
    (earlyScope := EarlyScope.unresolved) : Except Issue (Option (Result Party)) :=
  assessOn c.denominated other basis n reading awareness earlyScope

theorem assessed_account [DecidableEq Party] (c : Case Party) (other : Book String Party) (basis : Basis Party)
    (n : Setoff.Notice Party) (reading : Reading) (awareness) (earlyScope) (r : Result Party)
    (run : assess c other basis n reading awareness earlyScope = .ok (some r)) : FromAccount c n basis r :=
  assessed_on c.denominated other basis n reading awareness earlyScope r run

end Obligations.AssignedSetoff
