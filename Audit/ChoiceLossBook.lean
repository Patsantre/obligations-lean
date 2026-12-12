import Audit.Paragraphs
import Obligations.ChoiceConsequences

namespace Obligations.Audit.ChoiceLossBook
open ChoiceOfPerformance ChoiceTiming ChoiceConsequences Consistency
open Discharge (Book)
open Impossibility (Loss Key)

def agreement (who : Holder) : Alternative Bool :=
  ⟨fun _ => True,⟨false,true,by decide,trivial,trivial⟩,who⟩

instance (who : Holder) : DecidablePred (agreement who).available := fun _ => isTrue trivial

/-- false — утрачиваемый предмет, true — второй предмет. По каждому исходу
выбора дана книга соответствующей обязанности с теми же сторонами. -/
structure Case (P : Type) where
  holder : Holder
  deadline : Deadline holder
  calendar : PerformanceTerm.Calendar
  formed : Nat
  loss : Loss P
  otherDuty : String
  different : otherDuty ≠ loss.target.duty
  book : Bool → Book String P
  cause : ChoiceConsequences.Responsibility

def selection (c : Case P) (events : List (Event Bool)) :=
  electionAsOf (agreement c.holder) c.deadline c.calendar c.formed c.loss.when.day events

def otherKey (c : Case P) : Key P := {c.loss.target with duty := c.otherDuty}

inductive Reading where | fixedSubjectOnly | plenum54

inductive Outcome where
  | openBeforeChoice
  | beforeChoice (result : Consequence)
  | affected (status : Impossibility.Status) (inKind : Nat)
  | otherSubject (remaining : Nat)
  deriving DecidableEq

/-- Срез в момент утраты. Входной журнал содержит только события,
старшинство которых по отношению к утрате установлено. Для ветви до выбора
требуется подтверждённая постоянная невозможность. -/
def read [DecidableEq P] (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment)
    (reading : Reading) : Except (Damages.Issue String) Outcome := do
  let e := c.loss
  if seen.before e.when || e.when.day < c.formed then throw .chronology
  let some occurred := e.occurred.atTime seen | throw (.factNeeded e.id)
  if !occurred then throw .scope
  match selection c events with
  | some chosen =>
    if chosen.selected then
      return .otherSubject (← (c.book true).remaining (otherKey c) e.when seen)
    let r ← e.apply (c.book false) e.when seen
    return .affected r.status (← r.inKind)
  | none =>
    if e.extent != .whole then throw .scope
    if e.means.possible seen == some true || e.means.permanent.atTime seen == some false then throw .scope
    if e.means.possible seen != some false || e.means.permanent.atTime seen != some true then throw (.factNeeded e.id)
    match reading with
    | .fixedSubjectOnly => return .openBeforeChoice
    | .plenum54 =>
      match ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar e.when.day) c.cause with
      | none => return .openBeforeChoice
      | some v => return .beforeChoice v

/-- Эффективный выбор из журнала даёт именно тот предмет, который допускают
все выводы зарегистрированной модели выбора. -/
theorem selection_witness (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment)
    (clock : seen.before c.loss.when = false) (e : Election (agreement c.holder))
    (_selected : selection c events = some e) :
    let a : Assessment (ChoiceConsistency.Declaration Bool) Unit :=
      ⟨⟨agreement c.holder,e.priorStage,e.initiative,e.selected⟩,c.loss.when,seen,()⟩
    Composition.Witness (ChoiceConsistency.alternative Bool) a (some e.selected) := by
  intro a
  have ref : Paragraphs.Specializes (ChoiceConsistency.alternative Bool)
      (Paragraphs.entry ⟨.notion,3⟩).statement := .typeArg Bool .direct
  obtain ⟨o,w⟩ := ref.realizable (Paragraphs.entry ⟨.notion,3⟩).proved a clock
  have eq := w.2 true () (some e.selected) ⟨e.authorized,rfl⟩
  exact eq ▸ w

theorem fixed_result [DecidableEq P] (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment)
    (clock : seen.before c.loss.when = false) (formed : c.formed ≤ c.loss.when.day)
    (occurred : c.loss.occurred.atTime seen = some true) (e : Election (agreement c.holder))
    (selected : selection c events = some e) (reading : Reading) :
    let a : Assessment (ChoiceConsistency.Declaration Bool) Unit :=
      ⟨⟨agreement c.holder,e.priorStage,e.initiative,e.selected⟩,c.loss.when,seen,()⟩
    Composition.Witness (ChoiceConsistency.alternative Bool) a (some e.selected) ∧
      read c events seen reading =
        if e.selected then ((c.book true).remaining (otherKey c) c.loss.when seen).map Outcome.otherSubject
        else (c.loss.apply (c.book false) c.loss.when seen).bind
          (fun r => r.inKind.map (Outcome.affected r.status)) := by
  refine ⟨selection_witness _ _ _ clock _ selected,?_⟩
  simp [read,clock,Nat.not_lt.mpr formed,occurred,selected,bind,Except.bind,pure,Except.pure,Except.map]

theorem before_election [DecidableEq P] (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment)
    (clock : seen.before c.loss.when = false) (formed : c.formed ≤ c.loss.when.day)
    (occurred : c.loss.occurred.atTime seen = some true) (undecided : selection c events = none)
    (whole : c.loss.extent = .whole) (lost : c.loss.means.possible seen = some false)
    (permanent : c.loss.means.permanent.atTime seen = some true) :
    let consequence := ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause
    assessLoss (agreement c.holder) c.deadline c.calendar c.formed c.loss.when.day events false true
      (by decide) (fun p => by cases p <;> simp [agreement]) c.cause = .beforeElection consequence ∧
    read c events seen .fixedSubjectOnly = .ok .openBeforeChoice ∧
    read c events seen .plenum54 = .ok (consequence.elim .openBeforeChoice Outcome.beforeChoice) := by
  unfold selection at undecided
  cases h : ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause <;>
    simp [assessLoss,read,clock,Nat.not_lt.mpr formed,occurred,selection,undecided,whole,lost,permanent,h,
      bind,Except.bind,pure,Except.pure,Option.elim]

/-- В каждом из двух журналов порядок установлен. Вставка утраты возможна
между любыми двумя записями общей хронологии, в том числе в начале и конце. -/
inductive Merge : List X → List X → List X → Prop where
  | nil : Merge [] [] []
  | left : Merge xs ys zs → Merge (x :: xs) ys (x :: zs)
  | right : Merge xs ys zs → Merge xs (y :: ys) (y :: zs)

private theorem append_merge (xs ys : List X) : Merge xs ys (xs ++ ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact .nil
    | cons y ys ih => exact .right ih
  | cons x xs ih => exact .left ih

/-- Все начальные участки совместной хронологии. Совпадающие версии могут
повторяться, что сохраняет привязку расчёта к порядку событий. -/
def prefixes (xs ys : List X) : List (List X) :=
  [] :: ((match xs with
    | [] => []
    | x :: rest => (prefixes rest ys).map (x :: ·)) ++
    (match ys with
    | [] => []
    | y :: rest => (prefixes xs rest).map (y :: ·)))
termination_by xs.length + ys.length
decreasing_by all_goals simp_wf; omega

theorem mem_append (x : X) (xs ys : List X) : x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.cons_append,List.mem_cons,ih,or_assoc]

theorem prefixes_exact (xs ys pre : List X) :
    pre ∈ prefixes xs ys ↔ ∃ tail, Merge xs ys (pre ++ tail) := by
  induction pre generalizing xs ys with
  | nil => exact ⟨fun _ => ⟨_,append_merge ..⟩,fun _ => by rw [prefixes.eq_def]; exact .head _⟩
  | cons z zs ih =>
    rw [prefixes.eq_def]
    simp only [List.mem_cons,(show z :: zs ≠ [] by intro h; cases h),false_or,mem_append]
    constructor
    · rintro (left | right)
      · cases xs with
        | nil => cases left
        | cons x xs =>
          obtain ⟨pre,mem,eq⟩ := List.mem_map.mp left
          cases eq
          obtain ⟨tail,merged⟩ := (ih xs ys).mp mem
          exact ⟨tail,.left merged⟩
      · cases ys with
        | nil => cases right
        | cons y ys =>
          obtain ⟨pre,mem,eq⟩ := List.mem_map.mp right
          cases eq
          obtain ⟨tail,merged⟩ := (ih xs ys).mp mem
          exact ⟨tail,.right merged⟩
    · rintro ⟨tail,merged⟩
      cases merged with
      | left m =>
        exact Or.inl (List.mem_map.mpr ⟨zs,(ih _ _).mpr ⟨tail,m⟩,rfl⟩)
      | right m =>
        exact Or.inr (List.mem_map.mpr ⟨zs,(ih _ _).mpr ⟨tail,m⟩,rfl⟩)

abbrev SameDay (day : Nat) := {e : Event Bool // e.form.day = some day}

def alternatives [DecidableEq P] (c : Case P) (prior : List (Event Bool))
    (xs ys : List (SameDay c.loss.when.day)) (seen : Surety.Moment) (reading : Reading) :=
  (prefixes xs ys).map fun pre => read c (prior ++ pre.map Subtype.val) seen reading

theorem alternatives_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool))
    (xs ys : List (SameDay c.loss.when.day)) (seen : Surety.Moment) (reading : Reading) (answer) :
    answer ∈ alternatives c prior xs ys seen reading ↔
      ∃ pre tail, Merge xs ys (pre ++ tail) ∧ read c (prior ++ pre.map Subtype.val) seen reading = answer := by
  unfold alternatives
  rw [List.mem_map]
  constructor
  · rintro ⟨pre,mem,eq⟩
    obtain ⟨tail,m⟩ := (prefixes_exact ..).mp mem
    exact ⟨pre,tail,m,eq⟩
  · rintro ⟨pre,tail,m,eq⟩
    exact ⟨pre,(prefixes_exact ..).mpr ⟨tail,m⟩,eq⟩

/-- Подтверждение одного правового результата требует успешного расчёта
по каждой допустимой хронологии. -/
def confirms [DecidableEq P] (c : Case P) (prior : List (Event Bool))
    (xs ys : List (SameDay c.loss.when.day)) (seen : Surety.Moment) (reading : Reading) (answer : Outcome) :=
  (alternatives c prior xs ys seen reading).all (fun r => r.toOption == some answer)

theorem confirms_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool))
    (xs ys : List (SameDay c.loss.when.day)) (seen : Surety.Moment) (reading : Reading) (answer : Outcome) :
    confirms c prior xs ys seen reading answer = true ↔
      ∀ pre tail, Merge xs ys (pre ++ tail) → read c (prior ++ pre.map Subtype.val) seen reading = .ok answer := by
  unfold confirms
  rw [List.all_eq_true]
  have ok (r : Except (Damages.Issue String) Outcome) :
      (r.toOption == some answer) = true ↔ r = .ok answer := by cases r <;> simp [Except.toOption]
  constructor
  · intro test pre tail m
    exact (ok _).mp (test _ ((alternatives_exact ..).mpr ⟨pre,tail,m,rfl⟩))
  · intro all r mem
    obtain ⟨pre,tail,m,rfl⟩ := (alternatives_exact ..).mp mem
    exact (ok _).mpr (all pre tail m)

/-- Позднейшее чтение конкретизирует только открытую ветвь до выбора. -/
def supplement (c : Case P) : Outcome → Outcome
  | .openBeforeChoice =>
    (ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause).elim
      .openBeforeChoice Outcome.beforeChoice
  | x => x

theorem readings_related [DecidableEq P] (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment) :
    read c events seen .plenum54 = (read c events seen .fixedSubjectOnly).map (supplement c) := by
  unfold read
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  repeat' first | split | rfl
  all_goals first | contradiction | rfl | simp_all [Except.map,supplement,Option.elim]

theorem readings_differ [DecidableEq P] (c : Case P) (events : List (Event Bool)) (seen : Surety.Moment) :
    read c events seen .fixedSubjectOnly ≠ read c events seen .plenum54 ↔
      read c events seen .fixedSubjectOnly = .ok .openBeforeChoice ∧
        ∃ v, ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause = some v := by
  rw [readings_related]
  cases read c events seen .fixedSubjectOnly with
  | error => simp [Except.map]
  | ok x =>
    cases x <;> simp [Except.map,supplement]
    cases ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause <;>
      simp [Option.elim]

private def t (day : Nat) : Surety.Moment := ⟨day,0⟩
private def key (duty : String) : Key String := ⟨"договор",duty,"должник","кредитор"⟩
private def entry (duty : String) : Discharge.Duty String String :=
  let k := key duty
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 25)
  ⟨{schedule := ⟨ref,t 1,1,[⟨t 25,1⟩],[],t 40⟩},false⟩
def paintingCase : Case String :=
  let yes := ClaimTransfer.Statutory.Evidence.decided true (t 1)
  let no := ClaimTransfer.Statutory.Evidence.decided false (t 1)
  {holder := .debtor,deadline := .prescribed (.fixed ⟨1,20,by decide⟩),calendar := {},formed := 1,
   loss := {id := "гибель",target := key "вещь А",when := t 15,occurred := yes,
            means := ⟨no,no,yes⟩,debtorRisk := .assessed no,otherCreditorRisk := no,creditorCausedByFault := no},
   otherDuty := "вещь Б",different := by decide,
   book := fun selected => {duties := [entry (if selected then "вещь Б" else "вещь А")]},
   cause := .neither}

private def notice (choice : Bool) : Event Bool := ⟨.notice .debtor (.received 15),choice⟩

example : read paintingCase [notice false] (t 16) .fixedSubjectOnly = .ok (.affected .extinguished 0) ∧
    read paintingCase [notice true] (t 16) .fixedSubjectOnly = .ok (.otherSubject 1) ∧
    read paintingCase [] (t 16) .fixedSubjectOnly = .ok .openBeforeChoice ∧
    read paintingCase [] (t 16) .plenum54 = .ok (.beforeChoice .remainingPerformance) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def stamped (v : Bool) : SameDay paintingCase.loss.when.day := ⟨notice v,rfl⟩

private def scenarios (xs ys : List (SameDay paintingCase.loss.when.day)) :=
  ((alternatives paintingCase [] xs ys (t 16) .fixedSubjectOnly).map Except.toOption).eraseDups

#guard scenarios [stamped false] [stamped true] ==
  [some .openBeforeChoice,some (.affected .extinguished 0),some (.otherSubject 1)]
#guard scenarios [stamped false,stamped true] [] ==
  [some .openBeforeChoice,some (.affected .extinguished 0)]
#guard confirms paintingCase [⟨.notice .debtor (.received 14),true⟩] [stamped false] [] (t 16)
  .plenum54 (.otherSubject 1)
#guard !(confirms paintingCase [] [stamped false] [stamped true] (t 16) .plenum54 (.otherSubject 1))

end Obligations.Audit.ChoiceLossBook
