import Audit.Trial272.Review

/-! Декларация о сроке рассмотрения из гл. 3 § 19 п. 2 (с. 185–186).
Комплект получен полностью. Отдельно оговариваются возможность сокращения
периода и применение календаря главы 2 модели. Остальные вопросы гарантии
здесь не решаются. -/
namespace B5.WindowTest
open Obligations Obligations.Audit Trial272 PerformanceTerm IndependentGuarantee.Examination
open Trial272.Review.P137

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

/-- Увидеть пропущенный рабочий день можно, не вызывая функцию переноса. -/
def firstOpen (cal : Calendar) (n k : Nat) : Prop :=
  n ≤ k ∧ k ∉ cal.closedDays ∧ ∀ e, n ≤ e → e < k → e ∈ cal.closedDays

theorem leastDay (cal : Calendar) (n k : Nat) :
    firstOpen cal n k ↔ k = cal.lastDay n := by
  have h := cal.firstOpenAtOrAfter n
  constructor
  · rintro ⟨le,op,f⟩
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro hn
      exact h.2.1 (f _ h.1 (by omega))
    · apply Nat.le_of_not_gt
      intro hn
      exact op (h.2.2 _ le (by omega))
  · rintro rfl
    exact h

theorem reviewCriterion (d : Option Nat) (cal : Calendar) (a : Surety.Moment) (x y : Nat) :
    (reviewWindow d cal a).map (fun w => (w.first,w.last)) = .ok (x,y) ↔
      0 < d.getD 5 ∧ d.getD 5 ≤ 30 ∧ x = a.day + 1 ∧ firstOpen cal (a.day + d.getD 5) y := by
  rw [leastDay, BookExamination.clause]

def earlierClosed (cal : Calendar) (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => earlierClosed cal n k && decide (k < n ∨ k ∈ cal.closedDays)

theorem earlier (cal : Calendar) (n k : Nat) :
    earlierClosed cal n k = true ↔ ∀ e, n ≤ e → e < k → e ∈ cal.closedDays := by
  induction k with
  | zero => simp [earlierClosed, Nat.not_lt_zero]
  | succ k ih =>
    rw [earlierClosed,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨prior,last⟩ e lo hi
      by_cases h : e = k
      · subst e
        exact last.resolve_left (Nat.not_lt_of_ge lo)
      · exact prior e lo (by omega)
    · intro a
      refine ⟨fun e h b => a e h (by omega),?_⟩
      by_cases h : k < n
      · exact Or.inl h
      · exact Or.inr (a k (by omega) (by omega))

def openTest (cal : Calendar) (n k : Nat) : Bool :=
  decide (n ≤ k) && decide (k ∉ cal.closedDays) && earlierClosed cal n k

theorem checkLeast (cal : Calendar) (n k : Nat) :
    openTest cal n k = true ↔ firstOpen cal n k := by
  simp [openTest, firstOpen, earlier, and_assoc]

def validDates (d : Option Nat) (cal : Calendar) (received asOf : Nat) (answer : Record) : Bool :=
  let n := d.getD 5
  if n == 0 || n > 30 then answer == [0,0,0,0]
  else match answer with
    | [1,x,y,b] => x == received + 1 && openTest cal (received+n) y && b == bit (y < asOf)
    | _ => false

theorem validation (d : Option Nat) (cal : Calendar) (a : Surety.Moment) (t x y b : Nat) :
    validDates d cal a.day t [1,x,y,b] = true ↔
    (reviewWindow d cal a).map (fun w => (w.first,w.last)) = .ok (x,y) ∧ b = bit (y < t) := by
  rw [reviewCriterion]
  by_cases h : 0 < d.getD 5 ∧ d.getD 5 ≤ 30
  · have hn : d.getD 5 ≠ 0 := by omega
    have h' : ¬ d.getD 5 > 30 := by omega
    simp [validDates,h.1,h.2,hn,h',checkLeast]
  · have ha : d.getD 5 = 0 ∨ d.getD 5 > 30 := by omega
    rcases ha with hz|hg
    · simp [validDates,hz]
    · simp [validDates,hg,Nat.not_le_of_gt hg]

def data (clause n shut : Nat) :=
  hearing docketKey [clause,n,shut] 20 20 0
def optionDays (clause n : Nat) : Option Nat := if on clause then some n else none
def calendar (shut : Nat) : Calendar := {closedDays := if on shut then [19] else []}
def precise (clause n shut : Nat) := validDates (optionDays clause n) (calendar shut) 14 20

theorem noClause (n m shut : Nat) :
    (actual (data 0 n shut),separate (data 0 n shut)) =
    (actual (data 0 m shut),separate (data 0 m shut)) := rfl

theorem probe :
    actual (data 1 1 0) = [[1,15,15,1]] ∧ separate (data 1 1 0) = [[1,15,15,1]] ∧
    balance (data 1 1 0) [1,15,16,1] = true ∧ precise 1 1 0 [1,15,16,1] = false ∧
    balance (data 1 1 0) [1,15,15,0] = true ∧ precise 1 1 0 [1,15,15,0] = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noDate (d : Option Nat) (cal : Calendar) (a : Surety.Moment) (t : Nat) :
    validDates d cal a.day t [0,0,0,0] = true ↔
    (reviewWindow d cal a) = .error (.reviewClause (d.getD 5)) := by
  by_cases h : 0 < d.getD 5 ∧ d.getD 5 ≤ 30
  · have hn : d.getD 5 ≠ 0 := by omega
    have h' : ¬ d.getD 5 > 30 := by omega
    simp [validDates,reviewWindow,h,hn,h']
    intro e
    cases e
  · have ha : d.getD 5 = 0 ∨ d.getD 5 > 30 := by omega
    rcases ha with hz|hg
    · simp [validDates,reviewWindow,hz]
      rfl
    · simp [validDates,reviewWindow,hg,Nat.not_le_of_gt hg]
      rfl

/-- Приводимая формула об ином сроке и осторожное чтение пояснения
об увеличении. Вторая версия оставляет открытым вопрос о более коротких
периодах. Она не запрещает их и не подставляет вместо них пять дней. -/
def fromText (inclShort : Bool) (d : Option Nat) : Option Nat :=
  let n := d.getD 5
  if (n>0 && n≤30 && (inclShort || n≥5)) then some n else none

theorem notRuledOut (d : Option Nat) :
    fromText true d ≠ fromText false d ↔ 0 < d.getD 5 ∧ d.getD 5 < 5 := by
  simp [fromText]
  split <;> split <;> simp_all <;> omega

def evaluate : List Nat → Outcomes
  | [c,n,shut] =>
    let ev := data c n shut
    let d := optionDays c n
    let report := [fromText true d,fromText false d].map (·.getD 0)
    match actual ev,separate ev with
    | [a],[b] =>
      let t := fun z => [bit (balance ev z),bit (precise c n shut z)]
      match a with
      | [v,f,k,l] =>
        let e := [v,f,k+1,l]
        let r := [v,f,k,1-l]
        [a,b,report,t a,e,t e,r,t r]
      | _ => []
    | _,_ => []
  | _ => []

end B5.WindowTest
