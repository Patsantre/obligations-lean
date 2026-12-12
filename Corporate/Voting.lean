import Lean

/-!
Число голосов на очном заседании ООО. Федеральный закон от 08.02.1998 № 14-ФЗ,
пп. 1–2 ст. 19, подп. 2 и 11 п. 2 ст. 33, пп. 2, 5 и 7 ст. 37.
Источники и предпосылки квалификации вопроса приведены в LAWS.md.
-/
namespace Corporate.Voting

/-- Каждый участник представлен одной строкой, включая отсутствующих.
Вес голоса по существу вопроса установлен до расчёта, в общей целой единице. -/
inductive Position where
  | absent | yes | registeredWithoutYes
  deriving DecidableEq, Repr

structure Ballot where
  memberId : String
  weight : Nat
  position : Position
  deriving Repr

/-- Дополнительный порог «не менее n/d» по закону или уставу. -/
structure Quota where
  numerator : Nat
  denominator : Nat
  positive : 0 < numerator
  withinWhole : numerator ≤ denominator

inductive Motion where
  | ordinary (extra : Option Quota := none)
  | charterAmendment (extra : Option Quota := none)
  | generalContributions (extra : Option Quota := none) -- п. 1 ст. 19
  | memberApplication                                  -- п. 2 ст. 19
  | outsiderApplication (charterAllowsAdmission : Bool)
  | reorganizationOrLiquidation
  | chairElection -- председатель избирается, устав сохраняет порядок п. 5 ст. 37

structure Tally where
  registered : Nat := 0
  yesMembers : Nat := 0
  totalWeight : Nat := 0
  yesWeight : Nat := 0
  deriving Repr

def tally : List Ballot → Tally
  | [] => {}
  | v :: rest =>
    let t := tally rest
    let present := v.position != .absent
    let yes := v.position == .yes
    { registered := t.registered + (if present then 1 else 0)
      yesMembers := t.yesMembers + (if yes then 1 else 0)
      totalWeight := t.totalWeight + v.weight
      yesWeight := t.yesWeight + (if yes then v.weight else 0) }

def majority (yes total : Nat) : Bool := 2 * yes > total
def twoThirds (yes total : Nat) : Bool := 3 * yes ≥ 2 * total

def meetsExtra (extra : Option Quota) (yes total : Nat) : Bool :=
  match extra with
  | none => true
  | some q => q.denominator * yes ≥ q.numerator * total

inductive Outcome where
  | thresholdMet | thresholdMissed | admissionBarred
  | invalidRoster
  deriving DecidableEq, Repr

private def threshold (met : Bool) : Outcome :=
  if met then .thresholdMet else .thresholdMissed

/-- Полнота списка и установление личности участников — факты дела.
Пустой список, пустые/повторные идентификаторы и нулевые веса вне модели. -/
def validRoster (votes : List Ballot) : Bool :=
  !votes.isEmpty && votes.all (fun v => !v.memberId.isEmpty && v.weight > 0) &&
    (votes.map Ballot.memberId).eraseDups.length == votes.length

def assess (motion : Motion) (votes : List Ballot) : Outcome :=
  if validRoster votes then
    let t := tally votes
    match motion with
    | .chairElection =>
        threshold (majority t.yesMembers t.registered)
    | .ordinary extra =>
        threshold (majority t.yesWeight t.totalWeight && meetsExtra extra t.yesWeight t.totalWeight)
    | .charterAmendment extra | .generalContributions extra =>
        threshold (twoThirds t.yesWeight t.totalWeight && meetsExtra extra t.yesWeight t.totalWeight)
    | .outsiderApplication false => .admissionBarred
    | .memberApplication | .outsiderApplication true | .reorganizationOrLiquidation =>
        threshold (votes.all (fun v => v.position == .yes))
  else .invalidRoster

/-- Когда подсчёт обычного большинства от явки меняет исход.
Это обобщение раннего OOOMajority.lean использует предикат рабочей модели. -/
theorem attendance_disagreement (yes present total : Nat) (h : present ≤ total) :
    majority yes present ≠ majority yes total ↔ present < 2 * yes ∧ 2 * yes ≤ total := by
  unfold majority
  simp only [ne_eq, decide_eq_decide]
  omega

theorem twoThirds_implies_majority (yes total : Nat) (nonempty : 0 < total)
    (h : twoThirds yes total = true) : majority yes total = true := by
  simp [twoThirds] at h
  simp [majority]
  omega

theorem extra_cannot_lower_floor (floor : Bool) (q : Option Quota) (yes total : Nat)
    (h : (floor && meetsExtra q yes total) = true) : floor = true := by
  cases floor <;> simp_all

private theorem full_weight_of_unanimity (votes : List Ballot)
    (h : ∀ v ∈ votes, v.position = .yes) : (tally votes).yesWeight = (tally votes).totalWeight := by
  induction votes with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp [tally, h.1, ih h.2]

/-- Все случаи расхождения между п. 1 и п. 2 ст. 19 при обычном пороге. -/
theorem capital_routes_diverge (votes : List Ballot) (valid : validRoster votes = true) :
    assess (.generalContributions none) votes ≠ assess .memberApplication votes ↔
    (2 * (tally votes).totalWeight ≤ 3 * (tally votes).yesWeight ∧
      ∃ v ∈ votes, v.position ≠ .yes) := by
  have missing : (∃ v ∈ votes, v.position ≠ .yes) ↔ ¬ (∀ v ∈ votes, v.position = .yes) := by
    rw [Classical.not_forall]
    simp only [Classical.not_imp]
  rw [missing]
  by_cases unanimous : ∀ v ∈ votes, v.position = .yes
  · have enough : 2 * (tally votes).totalWeight ≤ 3 * (tally votes).yesWeight := by
      rw [full_weight_of_unanimity votes unanimous]
      omega
    simp [assess, valid, twoThirds, meetsExtra, threshold, enough, unanimous, if_pos unanimous]
    exact unanimous
  · simp [assess, valid, twoThirds, meetsExtra, threshold, unanimous]

private def roster (a b c : Position) : List Ballot :=
  [⟨"А", 60, a⟩, ⟨"Б", 30, b⟩, ⟨"В", 10, c⟩]

-- Два из трёх участников голосуют за. У них 40 из 100 голосов.
example : assess .chairElection (roster .registeredWithoutYes .yes .yes) = .thresholdMet ∧
    assess (.ordinary none) (roster .registeredWithoutYes .yes .yes) = .thresholdMissed := by decide

-- Из двоих зарегистрированных один за. Отсутствующий не входит в базу выборов председателя.
example : assess .chairElection (roster .yes .registeredWithoutYes .absent) = .thresholdMissed ∧
    assess .chairElection (roster .yes .absent .absent) = .thresholdMet := by decide

private def exactlyTwoThirds : List Ballot := [⟨"А", 2, .yes⟩, ⟨"Б", 1, .absent⟩]
private def threeQuarters : Quota := ⟨3, 4, by decide, by decide⟩

-- Тот же результат голосования по двум способам увеличения капитала.
example : assess (.generalContributions none) exactlyTwoThirds = .thresholdMet ∧
    assess .memberApplication exactlyTwoThirds = .thresholdMissed ∧
    assess (.generalContributions (some threeQuarters)) exactlyTwoThirds = .thresholdMissed := by decide

-- Ровно половина не образует большинства. При дробных долях округления нет.
example : assess (.ordinary none) [⟨"А", 1, .yes⟩, ⟨"Б", 1, .absent⟩] = .thresholdMissed ∧
    assess (.charterAmendment none) [⟨"А", 66, .yes⟩, ⟨"Б", 34, .absent⟩] = .thresholdMissed ∧
    assess (.charterAmendment none) [⟨"А", 67, .yes⟩, ⟨"Б", 33, .absent⟩] = .thresholdMet := by decide

example : assess .reorganizationOrLiquidation (roster .yes .yes .absent) = .thresholdMissed ∧
    assess .reorganizationOrLiquidation (roster .yes .yes .yes) = .thresholdMet ∧
    assess (.outsiderApplication false) (roster .yes .yes .yes) = .admissionBarred ∧
    assess (.outsiderApplication true) (roster .yes .yes .yes) = .thresholdMet := by decide

example : assess .memberApplication [] = .invalidRoster ∧
    assess .memberApplication [⟨"А", 1, .yes⟩, ⟨"А", 1, .yes⟩] = .invalidRoster ∧
    assess .memberApplication [⟨"А", 0, .yes⟩] = .invalidRoster := by decide

end Corporate.Voting
