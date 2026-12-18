import Audit.Trial272.Costs

/-!
Гл. 2 § 3. Бремя исполнения после проверки применимых оснований.
Ни порядок перечисления источников в книге, ни расположение полей
таблицы не используются как порядок старшинства.
-/
namespace Obligations.Audit.Trial272.ExpensePriority
open PerformanceCosts BookTerms BookCostRegister

abbrev Appointment := Evidence Unit
abbrev Beats := Source → Source → Bool

/-- Рассматривается одно превосходство между двумя основаниями.
Иные четыре источника остаются без новой иерархии. -/
def pair (mandatory : Bool) : Beats
  | .statute, .contract => mandatory
  | .contract, .statute => !mandatory
  | _, _ => false

def excluded (d : Appointment) (beats : Beats) (s : Source) :=
  sources.any fun t => beats t s && (d () t).isSome

def keep (d : Appointment) (beats : Beats) : Appointment :=
  fun _ s => if excluded d beats s then none else d () s

theorem retained_iff (d : Appointment) (p : Beats) (s : Source) (r : Role) :
    keep d p () s = some r ↔ d () s = some r ∧ excluded d p s = false := by
  unfold keep
  cases excluded d p s <;> simp

theorem opposition (d : Appointment) (p : Beats) :
    (∃ out, consistent (keep d p) out) ↔
    ¬ ∃ a b, d () a = some .debtor ∧ excluded d p a = false ∧
        d () b = some .creditor ∧ excluded d p b = false := by
  rw [assignment_exact]
  constructor
  · rintro ok ⟨a,b,h,k,u,v⟩
    exact ok ⟨(),a,b,(retained_iff ..).mpr ⟨h,k⟩,(retained_iff ..).mpr ⟨u,v⟩⟩
  · rintro ok ⟨⟨⟩,a,b,ha,hb⟩
    obtain ⟨h,k⟩ := (retained_iff ..).mp ha
    obtain ⟨u,v⟩ := (retained_iff ..).mp hb
    exact ok ⟨a,b,h,k,u,v⟩

theorem pair_has_survivor (d : Appointment) (b : Bool) (s : Source)
    (present : (d () s).isSome = true) : ∃ t, (keep d (pair b) () t).isSome = true := by
  cases h : excluded d (pair b) s with
  | false => exact ⟨s,by simp [keep,h,present]⟩
  | true =>
    obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
    obtain ⟨stronger,existsT⟩ := Bool.and_eq_true _ _ |>.mp ok
    have no : excluded d (pair b) t = false := by
      cases t <;> cases s <;> cases b <;> first | contradiction | rfl
    exact ⟨t,by simp [keep,no,existsT]⟩

theorem pair_unchanged_elsewhere (d : Appointment) (b : Bool) (s : Source)
    (l : s ≠ .statute) (c : s ≠ .contract) : keep d (pair b) () s = d () s := by
  cases s <;> first | contradiction | rfl

theorem link (law clause mandatory : Bool) :
    keep (Costs.information law clause) (pair mandatory) = Costs.retained law clause mandatory := by
  funext u s
  cases law <;> cases clause <;> cases mandatory <;> cases s <;> rfl

/-- Проверка произвольной явно заданной строгой шкалы. Предположения
только о числах шкалы. Выбор такой шкалы не приписывается автору. -/
theorem ranked (d : Appointment) (rank : Source → Nat)
    (strict : ∀ x y, rank x = rank y → x = y) :
    let chosenSources := keep d (fun t s => decide (rank s < rank t))
    ∃ out, consistent chosenSources out ∧ ∀ y, consistent chosenSources y → y = out := by
  let p : Beats := fun t s => decide (rank s < rank t)
  have lower (s t : Source) (r : Role) (n : excluded d p s = false)
      (v : d () t = some r) : rank t ≤ rank s := by
    apply Nat.le_of_not_gt
    intro more
    have e : excluded d p s = true := List.any_eq_true.mpr
      ⟨t,by cases t <;> simp [sources],by simp [p,more,v]⟩
    rw [e] at n
    contradiction
  have ok : ∃ out, consistent (keep d p) out := by
    rw [opposition]
    rintro ⟨a,b,h,k,u,v⟩
    have eq := strict a b (Nat.le_antisymm (lower b a _ v h) (lower a b _ k u))
    subst b
    rw [h] at u
    contradiction
  obtain ⟨o,ho⟩ := ok
  exact ⟨o,ho,fun other he => BookTerms.unique _ _ _ he ho⟩

/-- Статусы. 0 конфликт, 1 должник, 2 кредитор, 3 общее правило. -/
def classify (d : Appointment) : Nat :=
  if !clean d [()] then 0 else
  if has d () .creditor then 2 else if has d () .debtor then 1 else 3

theorem conflict_exact (d : Appointment) :
    classify d = 0 ↔ ¬ ∃ out, consistent d out := by
  rw [assignment_exact,← cleanExact _ [()] (by intro i; cases i; simp)]
  unfold classify
  cases clean d [()] <;> cases has d () .creditor <;> cases has d () .debtor <;> decide

def data (a b c e f g : Nat) : Appointment :=
  let role := fun x : Nat => if x == 1 then some Role.debtor else if x == 2 then some Role.creditor else none
  fun _ s => match s with
    | .statute => role a
    | .otherLegalAct => role b
    | .contract => role c
    | .natureOfDuty => role e
    | .custom => role f
    | .otherUsualRequirement => role g

def resolutions (d : Appointment) : List Nat :=
  [classify d, classify (keep d (pair true)), classify (keep d (pair false))]

/-- Даже при императивности закона исключение только договора
не отвечает на противоречащее указание обычая. -/
theorem another_source :
    resolutions (data 1 0 2 0 2 0) = [0,0,2] ∧
    resolutions (data 1 0 2 0 0 0) = [0,1,2] ∧
    resolutions (data 0 0 0 0 0 0) = [3,3,3] := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.Trial272.ExpensePriority
