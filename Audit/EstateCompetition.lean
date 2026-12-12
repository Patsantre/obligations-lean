import Audit.SoleHeirIdentity
import Audit.RecourseAllocation

namespace Obligations.Audit.EstateCompetition
open SoleHeirIdentity PluralObligation RecourseAllocation

/-- Отдельная расчётная трактовка. Индекс 0 — долг, по которому кредитор
оказался наследником. Остальные суммы — непогашенные требования других
кредиторов после зачтённых им платежей. Предполагается полный перечень. -/
def claims (b : EstateBudget) (others : Fin n → Nat) : Fin (n+1) → Nat :=
  Fin.cases b.outstanding others

def distributed (b : EstateBudget) (others : Fin n → Nat) :=
  min (b.value - b.alreadyUsed) (sumMembers (n+1) (claims b others))

abbrev Distribution (b : EstateBudget) (others : Fin n → Nat) :=
  Allocation (fun _ : Fin 1 => distributed b others) (claims b others)

private theorem room (b : EstateBudget) (others : Fin n → Nat) :
    sumMembers 1 (fun _ : Fin 1 => distributed b others) ≤ sumMembers (n+1) (claims b others) := by
  change distributed b others + 0 ≤ _
  simpa only [Nat.add_zero] using Nat.min_le_right (b.value - b.alreadyUsed) (sumMembers (n+1) (claims b others))

/-- Распределяется максимально доступная сумма в пределах всех требований.
Интервал относится к расчётной нагрузке на наследство. Конкретный размер
юридического прекращения при нехватке имущества требует своего основания. -/
def budgetRange (b : EstateBudget) (others : Fin n → Nat) : Except Death.Issue Range :=
  if b.value < b.alreadyUsed then .error (.debt .capacity)
  else .ok ⟨distributed b others - sumMembers n others,min (distributed b others) b.outstanding⟩

theorem range_characterization (b : EstateBudget) (others : Fin n → Nat) (r : Range)
    (read : budgetRange b others = .ok r) :
    Nonempty (Distribution b others) ∧ ∀ z,
      (∃ p : Distribution b others, p.amount 0 0 = z) ↔ r.low ≤ z ∧ z ≤ r.high := by
  unfold budgetRange at read
  split at read <;> try contradiction
  cases read
  refine ⟨allocation_exists _ _ (room b others),?_⟩
  intro z
  rw [range_exact _ _ (room b others),lower_from_total]
  change (_ - ((b.outstanding + sumMembers n others) - b.outstanding) ≤ z ∧ _) ↔ _
  simp [cellRange,claims]
  omega

theorem full_cover_range (b : EstateBudget) (others : Fin n → Nat)
    (enough : b.alreadyUsed + b.outstanding + sumMembers n others ≤ b.value) :
    budgetRange b others = .ok ⟨b.outstanding,b.outstanding⟩ := by
  have within : ¬ b.value < b.alreadyUsed := by omega
  have allFit : distributed b others = b.outstanding + sumMembers n others := by
    change min _ (b.outstanding + sumMembers n others) = _
    omega
  simp only [budgetRange,if_neg within,allFit]
  have lo : b.outstanding + sumMembers n others - sumMembers n others = b.outstanding := by omega
  have hi : min (b.outstanding + sumMembers n others) b.outstanding = b.outstanding := by omega
  rw [lo,hi]

/-- Расчёт на том же наследственном деле, которое проверяет модель полного
совпадения лиц. Ошибки доказательств, оценки и основного журнала сохраняются. -/
def rangeAt [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Death.Estate P Item) (cut known : Surety.Moment)
    (others : Fin n → Nat) : Except Death.Issue Range := do
  let b ← estateBudget e bond book estate cut known
  budgetRange b others

theorem agrees_without_competition [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Death.Estate P Item) (cut known : Surety.Moment)
    (amount : Nat) (full : openingAmount e bond book estate cut known = .ok amount) :
    rangeAt e bond book estate cut known (fun _ : Fin 0 => 0) = .ok ⟨amount,amount⟩ := by
  cases hb : estateBudget e bond book estate cut known with
  | error err => simp [openingAmount,hb,bind,Except.bind] at full
  | ok b =>
    unfold openingAmount at full
    simp [hb,bind,Except.bind] at full
    obtain ⟨rfl,within⟩ := (covered_iff ..).mp full
    simp [rangeAt,hb,bind,Except.bind]
    apply full_cover_range
    simpa [sumMembers] using within

/-- Если часть конкурирующего остатка фактически выплачена из наследства,
одна операция уменьшает как свободный предел, так и непогашенный долг.
Нижняя граница первого требования сохраняется, верхняя может уменьшиться. -/
theorem payment_to_competitor (b : EstateBudget) (owed payment : Nat)
    (withinDebt : payment ≤ owed) (withinEstate : b.alreadyUsed + payment ≤ b.value) :
    let before := fun _ : Fin 1 => owed
    let after := fun _ : Fin 1 => owed - payment
    let revised := {b with alreadyUsed := b.alreadyUsed + payment}
    ∃ r s, budgetRange b before = .ok r ∧ budgetRange revised after = .ok s ∧
      s.low = r.low ∧ s.high = min r.high (b.value - b.alreadyUsed - payment) := by
  intro before after revised
  have within : ¬ b.value < b.alreadyUsed := by omega
  have reduced : ¬ revised.value < revised.alreadyUsed := by dsimp [revised]; omega
  simp only [budgetRange,if_neg within,if_neg reduced,Except.ok.injEq]
  refine ⟨_,_,rfl,rfl,?_,?_⟩ <;>
    simp [distributed,claims,sumMembers,revised,before,after,
      show Fin.cases b.outstanding before (1 : Fin 2) = owed from rfl,
      show Fin.cases b.outstanding after (1 : Fin 2) = owed - payment from rfl] <;> omega

/-- Распределение с заранее указанными суммами возможно ровно при
соблюдении всех индивидуальных пределов и общего расхода. -/
theorem amounts_joint_iff (b : EstateBudget) (others : Fin n → Nat) (x : Fin (n+1) → Nat) :
    (∃ p : Distribution b others, p.amount 0 = x) ↔
      (∀ j, x j ≤ claims b others j) ∧ sumMembers (n+1) x = distributed b others := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨fun j => (p.cell_bounds 0 j).2.1,p.rows 0⟩
  · rintro ⟨fits,total⟩
    let spare := fun j => claims b others j - x j
    refine ⟨⟨fun _ => x,spare,fun _ => total,?_,?_⟩,rfl⟩
    · intro j
      have within := fits j
      change x j + 0 + (claims b others j - x j) = claims b others j
      omega
    · change sumMembers (n+1) spare + (distributed b others + 0) = _
      simpa only [Nat.add_zero,← total] using sum_remainder x (claims b others) fits

/-- Все ограничения на индивидуальные суммы должны выполняться в одной
таблице. Верх каждого интервала дополнительно ограничен остатком долга. -/
def fitsRanges (b : EstateBudget) (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) : Prop :=
  let upper := fun j => min (hi j) (claims b others j)
  (∀ j, lo j ≤ upper j) ∧ sumMembers (n+1) lo ≤ distributed b others ∧
    distributed b others ≤ sumMembers (n+1) upper

theorem ranges_joint_iff (b : EstateBudget) (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) :
    (∃ p : Distribution b others, ∀ j, lo j ≤ p.amount 0 j ∧ p.amount 0 j ≤ hi j) ↔
      fitsRanges b others lo hi := by
  let upper := fun j => min (hi j) (claims b others j)
  constructor
  · rintro ⟨p,bounds⟩
    have cap (j) : p.amount 0 j ≤ upper j := by
      have := (p.cell_bounds 0 j).2.1
      have := (bounds j).2
      dsimp [upper]
      omega
    have row := p.rows 0
    exact ⟨fun j => Nat.le_trans (bounds j).1 (cap j),
      row ▸ sum_le lo (p.amount 0) (fun j => (bounds j).1),row ▸ sum_le (p.amount 0) upper cap⟩
  · rintro ⟨fits,below,above⟩
    have space := sum_remainder lo upper fits
    change distributed b others ≤ sumMembers (n+1) upper at above
    let extra := distributed b others - sumMembers (n+1) lo
    obtain ⟨used,left,spent,each,_⟩ := split_capacity (fun j => upper j - lo j) extra (by dsimp [extra]; omega)
    let x := fun j => lo j + used j
    have inside (j) : lo j ≤ x j ∧ x j ≤ upper j := by
      have h := each j
      have bound : lo j ≤ upper j := fits j
      change lo j ≤ lo j + used j ∧ lo j + used j ≤ upper j
      omega
    have diff : (fun j => x j - lo j) = used := by funext j; dsimp [x]; omega
    have sum := sum_remainder lo x (fun j => (inside j).1)
    rw [diff,spent] at sum
    obtain ⟨p,same⟩ := (amounts_joint_iff b others x).mpr
      ⟨fun j => Nat.le_trans (inside j).2 (Nat.min_le_right ..),by dsimp [extra] at sum; omega⟩
    exact ⟨p,fun j => same ▸ ⟨(inside j).1,Nat.le_trans (inside j).2 (Nat.min_le_left ..)⟩⟩

private instance (b : EstateBudget) (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) :
    Decidable (fitsRanges b others lo hi) := by unfold fitsRanges; infer_instance

def checkBudgetRanges (b : EstateBudget) (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) :
    Except Death.Issue Bool :=
  if b.value < b.alreadyUsed then .error (.debt .capacity) else .ok (decide (fitsRanges b others lo hi))

theorem checkBudgetRanges_exact (b : EstateBudget) (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) :
    checkBudgetRanges b others lo hi = .ok true ↔ b.alreadyUsed ≤ b.value ∧
      ∃ p : Distribution b others, ∀ j, lo j ≤ p.amount 0 j ∧ p.amount 0 j ≤ hi j := by
  simp [checkBudgetRanges,ranges_joint_iff]
  split <;> simp_all <;> omega

def checkRangesAt [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Death.Estate P Item) (cut known : Surety.Moment)
    (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) : Except Death.Issue Bool := do
  let b ← estateBudget e bond book estate cut known
  checkBudgetRanges b others lo hi

theorem checkRangesAt_exact [DecidableEq P] (e : Death.Event P) (bond : Death.Bond P)
    (book : Discharge.Book String P) (estate : Death.Estate P Item) (cut known : Surety.Moment)
    (others : Fin n → Nat) (lo hi : Fin (n+1) → Nat) :
    checkRangesAt e bond book estate cut known others lo hi = .ok true ↔
      ∃ b, estateBudget e bond book estate cut known = .ok b ∧ b.alreadyUsed ≤ b.value ∧
        ∃ p : Distribution b others, ∀ j, lo j ≤ p.amount 0 j ∧ p.amount 0 j ≤ hi j := by
  cases h : estateBudget e bond book estate cut known with
  | error err => simp [checkRangesAt,h,bind,Except.bind]
  | ok b =>
    simp [checkRangesAt,h,bind,Except.bind,checkBudgetRanges_exact]

/-- При пределе 100 уже выплачено 20. Из свободных 80 при долгах 70, 10 и
20 на первый долг может приходиться любая целая сумма от 50 до 70. -/
theorem shortfall_example (z : Nat) :
    let b : EstateBudget := ⟨70,100,20⟩
    let others := fun i : Fin 2 => if i = 0 then 10 else 20
    (∃ p : Distribution b others, p.amount 0 0 = z) ↔ 50 ≤ z ∧ z ≤ 70 := by
  intro b others
  exact (range_characterization b others ⟨50,70⟩ rfl).2 z

/-- При свободном пределе 80 любые два из трёх указаний (60, 10, 20)
совместимы. Все три сразу потребовали бы 90. -/
theorem pairwise_but_not_joint :
    let b : EstateBudget := ⟨70,100,20⟩
    let others := fun i : Fin 2 => if i = 0 then 10 else 20
    let targets := fun i : Fin 3 => if i = 0 then 60 else claims b others i
    (∀ omit : Fin 3, ∃ p : Distribution b others, ∀ j, j ≠ omit → p.amount 0 j = targets j) ∧
      ¬ ∃ p : Distribution b others, p.amount 0 = targets := by
  intro b others targets
  constructor
  · intro omit
    let lo := fun j => if j = omit then 0 else targets j
    let hi := fun j => if j = omit then claims b others j else targets j
    have feasible : ∀ i : Fin 3, fitsRanges b others
        (fun j => if j = i then 0 else targets j) (fun j => if j = i then claims b others j else targets j) := by
      decide
    obtain ⟨p,h⟩ := (ranges_joint_iff b others lo hi).mpr (feasible omit)
    refine ⟨p,fun j kept => ?_⟩
    have bounds := h j
    simp [lo,hi,kept] at bounds
    omega
  · intro h
    have total := ((amounts_joint_iff b others targets).mp h).2
    exact (by decide : sumMembers 3 targets ≠ distributed b others) total

end Obligations.Audit.EstateCompetition
