import Audit.EstateCompetition

namespace Obligations.Audit.EstateRules
open PluralObligation Consistency EstateCompetition SoleHeirIdentity RecourseAllocation

/-- Вывод конкретного правила о сумме, приходящейся на одно требование. -/
structure Conclusion (Rule : Type) (n : Nat) where
  rule : Rule
  claim : Fin (n+1)
  bounds : Range

private def interval (cap : Nat) (j : Fin (n+1)) : List (Conclusion Rule n) → Range
  | [] => ⟨0,cap⟩
  | x :: xs =>
    let tail := interval cap j xs
    if x.claim = j then ⟨max x.bounds.low tail.low,min x.bounds.high tail.high⟩ else tail

private theorem interval_spec (cap value : Nat) (j : Fin (n+1)) (xs : List (Conclusion Rule n)) :
    let r := interval cap j xs
    r.low ≤ value ∧ value ≤ r.high ↔
      value ≤ cap ∧ ∀ x ∈ xs, x.claim = j → x.bounds.low ≤ value ∧ value ≤ x.bounds.high := by
  induction xs with
  | nil => simp [interval]
  | cons x xs ih =>
    dsimp only at ih ⊢
    by_cases same : x.claim = j
    · simp [interval,same,List.mem_cons] at *
      constructor
      · intro h
        have tail := ih.mp (by omega)
        exact ⟨tail.1,by omega,tail.2⟩
      · rintro ⟨capOk,head,all⟩
        have tail := ih.mpr ⟨capOk,all⟩
        omega
    · simp only [interval,if_neg same,List.mem_cons] at *
      rw [ih]
      constructor
      · rintro ⟨capOk,all⟩
        exact ⟨capOk,fun y mem eq => by
          rcases mem with rfl | old
          · contradiction
          · exact all _ old eq⟩
      · rintro ⟨capOk,all⟩
        exact ⟨capOk,fun y old eq => all y (Or.inr old) eq⟩

/-- Бюджет и остатки заданы на срезе. Применимые выводы и пробелы
зависят от выбранного чтения и доказательств, доступных на этот момент. -/
structure File (n : Nat) (P Item : Type) where
  death : Death.Event P
  bond : Death.Bond P
  book : Discharge.Book String P
  estate : Death.Estate P Item
  otherBalances : Surety.Moment → Surety.Moment → Fin n → Nat

abbrev Rules (n : Nat) (P Item Reading Rule : Type) :=
  Assessment (File n P Item) Reading → List (Conclusion Rule n)

private def budget [DecidableEq P] (a : Assessment (File n P Item) Reading) :=
  estateBudget a.history.death a.history.bond a.history.book a.history.estate a.cut a.knownThrough

def model [DecidableEq P] (rules : Rules n P Item Reading Rule)
    (gap : Assessment (File n P Item) Reading → Fin (n+1) → Prop) :
    Model (File n P Item) Reading Rule (Fin (n+1)) Range (Fin (n+1) → Nat) where
  admissible a := ∃ b, budget a = .ok b ∧ b.alreadyUsed ≤ b.value
  possible a amounts := ∃ b, budget a = .ok b ∧ b.alreadyUsed ≤ b.value ∧
    ∃ p : Distribution b (a.history.otherBalances a.cut a.knownThrough), p.amount 0 = amounts
  derives a rule j r := (⟨rule,j,r⟩ : Conclusion _ _) ∈ rules a
  satisfies amounts j r := r.low ≤ amounts j ∧ amounts j ≤ r.high
  gap := gap

def check [DecidableEq P] (rules : Rules n P Item Reading Rule) (a : Assessment (File n P Item) Reading) :
    Except Death.Issue Bool := do
  let b ← budget a
  let others := a.history.otherBalances a.cut a.knownThrough
  let bounds := fun j => interval (claims b others j) j (rules a)
  checkBudgetRanges b others (fun j => (bounds j).low) (fun j => (bounds j).high)

theorem check_iff_witness [DecidableEq P] (rules : Rules n P Item Reading Rule) (gap)
    (a : Assessment (File n P Item) Reading) :
    check rules a = .ok true ↔ ∃ amounts, Composition.Witness (model rules gap) a amounts := by
  cases h : budget a with
  | error err =>
    simp [check,h,bind,Except.bind,Composition.Witness,model]
  | ok b =>
    let es := rules a
    simp only [check,h,bind,Except.bind]
    rw [checkBudgetRanges_exact]
    change estateBudget _ _ _ _ _ _ = _ at h
    constructor
    · rintro ⟨used,p,all⟩
      refine ⟨p.amount 0,⟨b,h,used,p,rfl⟩,?_⟩
      intro rule j r mem
      exact ((interval_spec _ _ j es).mp (all j)).2 ⟨rule,j,r⟩ mem rfl
    · rintro ⟨amounts,⟨b',hb,used,p,rfl⟩,all⟩
      change estateBudget _ _ _ _ _ _ = _ at hb
      cases Except.ok.inj (h.symm.trans hb)
      refine ⟨used,p,fun j => (interval_spec _ _ j es).mpr ⟨(p.cell_bounds 0 j).2.1,?_⟩⟩
      rintro ⟨rule,k,r⟩ mem rfl
      exact all rule _ r mem

theorem global_iff_checks [DecidableEq P] (rules : Rules n P Item Reading Rule) (gap) :
    JointlyRealizable (model rules gap) ↔
      ∀ a, (model rules gap).admissible a → check rules a = .ok true := by
  constructor
  · intro h a valid
    exact (check_iff_witness rules gap a).mpr (h a valid)
  · intro h a valid
    exact (check_iff_witness rules gap a).mp (h a valid)

private theorem inAppend (x : X) (left right : List X) : x ∈ left ++ right ↔ x ∈ left ∨ x ∈ right := by
  induction left with
  | nil => simp
  | cons y ys ih => simp [List.mem_cons,ih,or_assoc]

private def indices : (k : Nat) → List (Fin k)
  | 0 => []
  | k+1 => 0 :: (indices k).map Fin.succ

private theorem covers_indices (j : Fin k) : j ∈ indices k := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    refine Fin.cases (.head _) (fun i => ?_) j
    exact .tail _ (List.mem_map.mpr ⟨i,ih i,rfl⟩)

inductive BudgetRule where
  | unpaidDebt | estateLimit
  deriving DecidableEq

private def limits (b : EstateBudget) (others : Fin n → Nat) (j : Fin (n+1)) :=
  cellRange (fun _ : Fin 1 => distributed b others) (claims b others) 0 j

/-- Два вывода по каждому требованию. Первый ограничивает его непогашенной
суммой. Второй учитывает свободное имущество и все остальные требования. -/
def budgetRules [DecidableEq P] : Rules n P Item Unit BudgetRule := fun a =>
  match budget a with
  | .error _ => []
  | .ok b =>
    let others := a.history.otherBalances a.cut a.knownThrough
    (indices (n+1)).map (fun j => ⟨.unpaidDebt,j,⟨0,claims b others j⟩⟩) ++
    (indices (n+1)).map (fun j => ⟨.estateLimit,j,limits b others j⟩)

theorem budget_rules_joint [DecidableEq P] (gap) :
    JointlyRealizable (model (budgetRules (n := n) (P := P) (Item := Item)) gap) := by
  intro a valid
  obtain ⟨b,h,used⟩ := valid
  let others := a.history.otherBalances a.cut a.knownThrough
  have room : sumMembers 1 (fun _ : Fin 1 => distributed b others) ≤ sumMembers (n+1) (claims b others) := by
    change distributed b others + 0 ≤ _
    simpa only [Nat.add_zero] using Nat.min_le_right (b.value - b.alreadyUsed) (sumMembers (n+1) (claims b others))
  obtain ⟨p⟩ := allocation_exists _ _ room
  refine ⟨p.amount 0,⟨b,h,used,p,rfl⟩,?_⟩
  intro rule j r mem
  change Conclusion.mk rule j r ∈ budgetRules a at mem
  simp only [budgetRules,h,inAppend,List.mem_map] at mem
  rcases mem with ⟨i,_,eq⟩ | ⟨i,_,eq⟩ <;> cases eq
  · exact ⟨Nat.zero_le _,(p.cell_bounds 0 j).2.1⟩
  · exact (range_exact _ _ room 0 j _).mp ⟨p,rfl⟩

theorem limits_apply_to_each [DecidableEq P] (a : Assessment (File n P Item) Unit)
    (b : EstateBudget) (h : budget a = .ok b) (j : Fin (n+1)) :
    let others := a.history.otherBalances a.cut a.knownThrough
    Conclusion.mk .unpaidDebt j ⟨0,claims b others j⟩ ∈ budgetRules a ∧
      Conclusion.mk .estateLimit j (limits b others j) ∈ budgetRules a := by
  simp only [budgetRules,h,inAppend,List.mem_map]
  exact ⟨Or.inl ⟨j,covers_indices j,rfl⟩,Or.inr ⟨j,covers_indices j,rfl⟩⟩

end Obligations.Audit.EstateRules
