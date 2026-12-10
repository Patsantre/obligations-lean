import Obligations.ChoiceSettlement
import Obligations.PerformanceTerm

/-! Сарбаш, гл. 2, §§ 16–17, с. 86–89. Срок и осуществление выбора.
Пункты 43–45 постановления Пленума ВС РФ № 54. Даты целые, срез на конец дня. -/

namespace Obligations.ChoiceTiming
open ChoiceOfPerformance PerformanceTerm UnilateralExercise ChoiceSettlement

/-- Разумный срок установлен по обстоятельствам. Показано требование
должника дать указания, юридически доставленное после истечения этого срока. -/
structure Request where
  reasonableThrough : Nat
  delivery : Delivery
  afterReasonable : ∀ d, delivery.day = some d → reasonableThrough < d
  allowance : Allowance := generalDemand

inductive Deadline : Holder → Type where
  /-- Установлен крайний срок. Выбор раньше разрешён. -/
  | prescribed (term : Term) : Deadline holder
  /-- Условия допускают выбор только внутри указанного периода. -/
  | onlyDuring (term : Term) : Deadline holder
  | byPerformanceTerm (term : Term) : Deadline .debtor
  | creditorInstructions (request : Request) : Deadline .creditor
  | thirdPartyInstructions (request : Request) : Deadline .thirdParty

inductive Phase where
  | beforeOpening
  | originalHolder
  | mayRequestInstructions
  | awaitingReply
  | successor
  deriving DecidableEq

private def untilEnd (term : Term) (cal : Calendar) (day : Nat) : Phase :=
  match term.schedule cal day with
  | .determined w => if w.last < day then .successor else .originalHolder
  | _ => .originalHolder

def Request.phase (r : Request) (cal : Calendar) (day : Nat) : Phase :=
  if day ≤ r.reasonableThrough then .originalHolder
  else match (Term.onDemand r.delivery r.allowance).schedule cal day with
    | .determined w => if w.last < day then .successor else .awaitingReply
    | _ => .mayRequestInstructions

def Deadline.phase (limit : Deadline holder) (cal : Calendar) (day : Nat) : Phase :=
  match limit with
  | .prescribed term | .byPerformanceTerm term => untilEnd term cal day
  | .onlyDuring term =>
    match term.schedule cal day with
    | .determined w =>
      if day < w.first then .beforeOpening else if w.last < day then .successor else .originalHolder
    | _ => .beforeOpening
  | .creditorInstructions r | .thirdPartyInstructions r => r.phase cal day

def Deadline.holderOn (limit : Deadline holder) (cal : Calendar) (day : Nat) : Holder :=
  if limit.phase cal day = .successor then
    match holder with
    | .debtor => .creditor
    | .creditor | .thirdParty => .debtor
  else holder

/-- Заявление доставлено управомоченному адресату. Выбор исполнением
должника датируется фактическим действием, которое в этом деле выражает
выбор. Полнота исполнения проверяется по самой обязанности. -/
inductive Form where
  | notice (fromParty : Holder) (delivery : Delivery)
  | byPerformance (day : Nat)

def Form.day : Form → Option Nat
  | .notice _ delivery => delivery.day
  | .byPerformance day => some day

def Form.actor : Form → Holder
  | .notice who _ => who
  | .byPerformance _ => .debtor

private def Form.successorAction : Form → Option Initiative
  | .notice .creditor _ => some .creditorDemands
  | .byPerformance _ => some .debtorPerforms
  | _ => none

structure Event (P : Type) where
  form : Form
  selected : P

structure Election (a : ChoiceOfPerformance.Alternative P) where
  selected : P
  day : Nat
  priorStage : ChoiceStage P
  initiative : Initiative
  authorized : Fixes a priorStage initiative (.fixed selected)

def Event.election (event : Event P) (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
    (limit : Deadline a.holder) (cal : Calendar) (formed asOf : Nat) : Option (Election a) := do
  let day ← event.form.day
  guard (formed ≤ day ∧ day ≤ asOf)
  if allowed : a.available event.selected then
    match limit.phase cal day with
    | .beforeOpening => none
    | .successor =>
      if event.form.successorAction = some (remedyForMissedChoice a.holder) then
        return ⟨event.selected, day, .deadlineMissed, _, .afterDeadline allowed⟩
      else none
    | _ =>
      if event.form.actor = a.holder then
        return ⟨event.selected, day, .awaitingChoice, _, .inTime allowed⟩
      else none
  else none

/-- Берём самое раннее состоявшееся волеизъявление. Если несколько событий
пришлись на один день, список передаёт установленную очерёдность внутри дня. -/
private def earlier {a : ChoiceOfPerformance.Alternative P} : Option (Election a) → Option (Election a) → Option (Election a)
  | prior, none => prior
  | none, next => next
  | some old, some next => if next.day < old.day then some next else some old

def electionAsOf (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available] (limit : Deadline a.holder)
    (cal : Calendar) (formed asOf : Nat) (events : List (Event P)) : Option (Election a) :=
  events.foldl (init := none) fun prior event =>
    earlier prior (event.election a limit cal formed asOf)

theorem laterEventKeepsChoice (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
    (limit : Deadline a.holder) (cal : Calendar) (formed asOf : Nat) (events : List (Event P))
    (next : Event P) (first later : Election a)
    (chosen : electionAsOf a limit cal formed asOf events = some first)
    (other : next.election a limit cal formed asOf = some later) (ordered : first.day ≤ later.day) :
    electionAsOf a limit cal formed asOf (events ++ [next]) = some first := by
  unfold electionAsOf at chosen ⊢
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, chosen, other]
  simp [earlier, Nat.not_lt_of_ge ordered]

/-- После выбора предмет определён с возникновения обязательства (п. 43).
Срок исполнения и момент, когда управомоченный фактически сделал выбор,
сохраняют самостоятельное значение. -/
structure Determined (Party Act : Type) where
  duty : Obligation Party Act
  formedOn : Nat
  selectedOn : Nat

def determinedAsOf (o : AlternativeDuty Party Act) [DecidablePred o.terms.available]
    (limit : Deadline o.terms.holder) (cal : Calendar) (formed asOf : Nat)
    (events : List (Event (Content Act))) : Option (Determined Party Act) := do
  let election ← electionAsOf o.terms limit cal formed asOf events
  return ⟨o.fixedDuty election.authorized, formed, election.day⟩

/-- Проверяем специальное основание п. 45. Предполагается, что должнику
для исполнения требовались указания, он готов был исполнить и этому
препятствовала только неопределённость предмета. В списке все
юридически значимые указания и действия, относящиеся к выбору. -/
def protectedForMissingDirections (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
    (limit : Deadline a.holder) (cal : Calendar) (formed asOf : Nat) (events : List (Event P))
    (onlyObstacle : Bool) : Bool :=
  onlyObstacle && formed ≤ asOf && a.holder ≠ .debtor &&
    (electionAsOf a limit cal formed asOf events).isNone

theorem noRequestNoSubstitution (last asOf : Nat) (elapsed : last < asOf) (cal : Calendar) :
    let r : Request := ⟨last, .undelivered, by simp [Delivery.day], generalDemand⟩
    r.phase cal asOf = .mayRequestInstructions := by
  simp [Request.phase, Nat.not_le_of_lt elapsed, Term.schedule, Delivery.day]
  rfl

end Obligations.ChoiceTiming
