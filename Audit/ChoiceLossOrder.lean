import Audit.ChoiceLossBook

namespace Obligations.Audit.ChoiceLossOrder
open ChoiceLossBook ChoiceTiming

private theorem merge_length {xs ys zs : List X} (m : Merge xs ys zs) :
    zs.length = xs.length + ys.length := by
  induction m <;> simp_all <;> omega

private def complete (xs ys : List X) :=
  (prefixes xs ys).filter (fun zs => decide (zs.length = xs.length + ys.length))

private theorem complete_exact (xs ys zs : List X) :
    zs ∈ complete xs ys ↔ Merge xs ys zs := by
  simp only [complete,List.mem_filter,decide_eq_true_eq,prefixes_exact]
  constructor
  · rintro ⟨⟨tail,m⟩,len⟩
    have size := merge_length m
    cases tail <;> simp_all <;> omega
  · intro m
    exact ⟨⟨[],by simpa using m⟩,merge_length m⟩

private def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (indices n).map Fin.succ

/-- none обозначает утрату, остальные ссылки содержат журнал и номер записи. -/
abbrev Mark (m n : Nat) := Option (Sum (Fin m) (Fin n))

private def leftRows (m n : Nat) : List (Mark m n) := (indices m).map (fun i => some (.inl i))
private def rightRows (m n : Nat) : List (Mark m n) := (indices n).map (fun j => some (.inr j))

/-- Строгое старшинство двух вхождений в общей хронологии. -/
inductive Precedes (a b : X) : List X → Prop where
  | here (later : b ∈ tail) : Precedes a b (a :: tail)
  | later (old : Precedes a b tail) : Precedes a b (x :: tail)

def before [DecidableEq X] (a b : X) : List X → Bool
  | [] => false
  | x :: tail => (decide (x = a) && decide (b ∈ tail)) || before a b tail

theorem before_exact [DecidableEq X] (a b : X) (rows : List X) :
    before a b rows = true ↔ Precedes a b rows := by
  induction rows with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨rfl,h⟩ | h)
      · exact .here h
      · exact .later h
    · intro h
      cases h with
      | here h => exact Or.inl ⟨rfl,h⟩
      | later h => exact Or.inr h

abbrev Links (m n : Nat) := List (Mark m n × Mark m n)

def Admissible (links : Links m n) (order : List (Mark m n)) :=
  (∃ day, Merge (leftRows m n) (rightRows m n) day ∧ Merge day [none] order) ∧
  ∀ edge ∈ links, Precedes edge.1 edge.2 order

def orders (links : Links m n) : List (List (Mark m n)) :=
  ((complete (leftRows m n) (rightRows m n)).bind (fun day => complete day [none])).filter
    (fun order => links.all (fun edge => before edge.1 edge.2 order))

theorem orders_exact (links : Links m n) (order : List (Mark m n)) :
    order ∈ orders links ↔ Admissible links order := by
  simp only [orders,Admissible,List.mem_filter,Consistency.Composition.member_bind,
    complete_exact,List.all_eq_true,before_exact]

def earlierEvents (xs ys : List (SameDay d)) :
    List (Mark xs.length ys.length) → List (Event Bool)
  | [] | none :: _ => []
  | some (.inl i) :: rest => (xs.get i).val :: earlierEvents xs ys rest
  | some (.inr j) :: rest => (ys.get j).val :: earlierEvents xs ys rest

/-- Отсутствие совместимой хронологии выделено отдельно. Ошибка правового
расчёта по любому допустимому порядку исключает подтверждение ответа. -/
def assess [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (reading : Reading) (links : Links xs.length ys.length) (answer : Outcome) :
    Option Bool :=
  match orders links with
  | [] => none
  | first :: rest => some ((first :: rest).all (fun order =>
      (read c (prior ++ earlierEvents xs ys order) seen reading).toOption == some answer))

theorem assess_none [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (reading : Reading) (links : Links xs.length ys.length) (answer : Outcome) :
    assess c prior xs ys seen reading links answer = none ↔ ¬ ∃ order, Admissible links order := by
  simp only [← orders_exact]
  cases h : orders links with
  | nil => simp [assess,h]
  | cons x xs => simp [assess,h]; exact ⟨x,by simp⟩

theorem assess_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (reading : Reading) (links : Links xs.length ys.length) (answer : Outcome) :
    assess c prior xs ys seen reading links answer = some true ↔
      (∃ order, Admissible links order) ∧ ∀ order, Admissible links order →
        read c (prior ++ earlierEvents xs ys order) seen reading = .ok answer := by
  have eq (r : Except (Damages.Issue String) Outcome) :
      (r.toOption == some answer) = true ↔ r = .ok answer := by cases r <;> simp [Except.toOption]
  simp only [← orders_exact]
  cases h : orders links with
  | nil => simp [assess,h]
  | cons x xs =>
    simp only [assess,h,Option.some.injEq,List.all_eq_true,eq]
    exact ⟨fun all => ⟨⟨x,.head _⟩,all⟩,And.right⟩

/-- В отчёте остаются исходный порядок и полный результат, включая причину
ошибки. Это позволяет различить разногласие исходов и нехватку фактов. -/
def reports [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (reading : Reading) (links : Links xs.length ys.length) :=
  (orders links).map fun order => (order,read c (prior ++ earlierEvents xs ys order) seen reading)

theorem reports_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (reading : Reading) (links : Links xs.length ys.length) (order result) :
    (order,result) ∈ reports c prior xs ys seen reading links ↔ Admissible links order ∧
      read c (prior ++ earlierEvents xs ys order) seen reading = result := by
  unfold reports
  rw [List.mem_map]
  constructor
  · rintro ⟨x,member,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(orders_exact ..).mp member,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨order,(orders_exact ..).mpr ok,rfl⟩

theorem confirmed_after_evidence [DecidableEq P] (c : Case P) (prior : List (Event Bool))
    (xs ys : List (SameDay c.loss.when.day)) (seen : Surety.Moment) (reading : Reading)
    (old new : Links xs.length ys.length) (answer : Outcome) (extendsOld : ∀ e ∈ old, e ∈ new)
    (consistent : ∃ order, Admissible new order)
    (was : assess c prior xs ys seen reading old answer = some true) :
    assess c prior xs ys seen reading new answer = some true := by
  obtain ⟨_,all⟩ := (assess_exact ..).mp was
  exact (assess_exact ..).mpr ⟨consistent,fun order h =>
    all order ⟨h.1,fun e mem => h.2 e (extendsOld e mem)⟩⟩

/-- В отчёте основной и более поздний вывод сопоставлены при одном порядке.
Совпавшая ошибка по-прежнему хранит причину, а открытый вопрос — свою метку. -/
def pairedReports [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (links : Links xs.length ys.length) :=
  (reports c prior xs ys seen .fixedSubjectOnly links).map fun (order,base) =>
    (order,base,base.map (supplement c))

theorem paired_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (links : Links xs.length ys.length) (order base later) :
    (order,base,later) ∈ pairedReports c prior xs ys seen links ↔ Admissible links order ∧
      read c (prior ++ earlierEvents xs ys order) seen .fixedSubjectOnly = base ∧
      read c (prior ++ earlierEvents xs ys order) seen .plenum54 = later := by
  rw [readings_related]
  unfold pairedReports
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨o,b⟩,mem,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
    obtain ⟨ok,read⟩ := (reports_exact ..).mp mem
    exact ⟨ok,read,congrArg (Except.map (supplement c)) read⟩
  · rintro ⟨admissible,rfl,rfl⟩
    exact ⟨(_, _),(reports_exact ..).mpr ⟨admissible,rfl⟩,rfl⟩

/-- Только эти хронологии требуют указать, какое чтение использовано,
чтобы воспроизвести результат. -/
def differingOrders [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (links : Links xs.length ys.length) :=
  ((pairedReports c prior xs ys seen links).filter
    (fun row => row.2.1.toOption != row.2.2.toOption)).map Prod.fst

theorem differences_exact [DecidableEq P] (c : Case P) (prior : List (Event Bool)) (xs ys : List (SameDay c.loss.when.day))
    (seen : Surety.Moment) (links : Links xs.length ys.length) (order) :
    order ∈ differingOrders c prior xs ys seen links ↔ Admissible links order ∧
      read c (prior ++ earlierEvents xs ys order) seen .fixedSubjectOnly = .ok .openBeforeChoice ∧
      ∃ v, ChoiceConsequences.beforeChoice (c.deadline.holderOn c.calendar c.loss.when.day) c.cause = some v := by
  rw [← readings_differ]
  let events := prior ++ earlierEvents xs ys order
  have different (b : Except (Damages.Issue String) Outcome) :
      (b.toOption != (b.map (supplement c)).toOption) = true ↔ b ≠ b.map (supplement c) := by
    cases b <;> simp [Except.map,Except.toOption]
  unfold differingOrders
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨o,b,l⟩,mem,rfl⟩
    obtain ⟨pair,ne⟩ := List.mem_filter.mp mem
    obtain ⟨ok,rfl,rfl⟩ := (paired_exact ..).mp pair
    rw [readings_related] at ne ⊢
    exact ⟨ok,(different _).mp ne⟩
  · rintro ⟨ok,ne⟩
    refine ⟨(order,read c events seen .fixedSubjectOnly,read c events seen .plenum54),
      List.mem_filter.mpr ⟨(paired_exact ..).mpr ⟨ok,rfl,rfl⟩,?_⟩,rfl⟩
    change ((read c events seen .fixedSubjectOnly).toOption != (read c events seen .plenum54).toOption) = true
    rw [readings_related] at ne ⊢
    exact (different _).mpr ne

private def notice (choice : Bool) : SameDay paintingCase.loss.when.day :=
  ⟨⟨.notice .debtor (.received 15),choice⟩,rfl⟩
private def left : Mark 1 1 := some (.inl 0)
private def right : Mark 1 1 := some (.inr 0)

private def verdict (links : Links 1 1) (out : Outcome) :=
  assess paintingCase [] [notice false] [notice true] ⟨16,0⟩ .fixedSubjectOnly links out

#guard verdict [(left,none),(left,right)] (.affected .extinguished 0) == some true
#guard verdict [(left,none)] (.affected .extinguished 0) == some false
#guard verdict [(none,left),(none,right)] .openBeforeChoice == some true
#guard verdict [(none,left),(left,right),(right,none)] .openBeforeChoice == none
#guard verdict [(left,left)] (.otherSubject 1) == none

private def sensitive (links : Links 1 1) :=
  differingOrders paintingCase [] [notice false] [notice true] ⟨16,0⟩ links

-- Утрата раньше обоих сообщений: два порядка хвоста и одно различие чтений.
#guard (sensitive []).length == 2
#guard (sensitive [(none,left),(none,right)]).length == 2
#guard (sensitive [(left,none)]).isEmpty

private def pendingLoss := {paintingCase with loss := {paintingCase.loss with occurred := .pending}}

private def pendingReasons := (pairedReports pendingLoss [] [] [] ⟨16,0⟩ []).all (fun row =>
  match row.2 with
  | (.error (.factNeeded x),.error (.factNeeded y)) => x == pendingLoss.loss.id && y == x
  | _ => false)
#guard pendingReasons
#guard (differingOrders pendingLoss [] [] [] ⟨16,0⟩ []).isEmpty

private def thirdParty : Case String := {paintingCase with
  holder := .thirdParty,
  deadline := .prescribed (.fixed ⟨1,20,by decide⟩),cause := .debtor}

#guard (pairedReports thirdParty [] [] [] ⟨16,0⟩ []).map (fun row => (row.2.1.toOption,row.2.2.toOption)) ==
  [(some .openBeforeChoice,some .openBeforeChoice)]

end Obligations.Audit.ChoiceLossOrder
