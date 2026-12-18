import Audit.JointFive.Registry

/-!
Три результата на одних фактах. Оценка правил не проверяет автоматически,
что вход включён в прежнее дело. Статусы допуска, совпадение двух способов
расчёта, ширина строк, инвариант и кратность отмечаются раздельно.
-/
namespace Obligations.Audit.SubjectB.Dockets
open Trial272 JointFive.Replay

def input (key : String) : List Nat → Input
  | goodKey::c::step::seen::knownStep::reading::facts =>
    ⟨(if goodKey == 1 then key else "", facts),⟨c,step⟩,⟨seen,knownStep⟩,reading⟩
  | _ => hearing "" [] 0 0 0

def same (a b : Input) : Bool :=
  a.history == b.history && a.cut == b.cut &&
  a.knownThrough == b.knownThrough && a.reading == b.reading

def rowReport (p : Trial) (a : Input) (xs : Outcomes) : Record :=
  [xs.length,xs.eraseDups.length] ++
    xs.map fun z => bit (z.length == p.width) + 2 * bit (p.invariant a z)

/-- В частности, ноль строк, одна строка ширины ноль, нули в строке
требуемой ширины и две разные строки имеют разные представления. -/
def inspect (p : Trial) (v : List Nat) : Outcomes :=
  let a := input p.key v
  let xs := p.applyRules a
  let ys := p.independent a
  [[p.width,bit (p.key==a.history.1),bit (p.docket.any (same a)),bit (p.good a)],
   rowReport p a xs, rowReport p a ys] ++ xs ++ ys

def dispatch : List Nat → Outcomes
  | code::v => match compared.get? code with
    | some (_,p) => inspect p v
    | none => []
  | [] => []

theorem same_iff (a b : Input) :
    same a b = true ↔ a = b := by
  cases a
  cases b
  simp [same,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem onList (p : Trial) (a : Input) :
    (p.docket.any (same a)) = true ↔ p.model.admissible a ∨
      (a.history.1 ≠ p.key ∧ a ∈ p.docket) := by
  simp only [List.any_eq_true,same_iff,Trial.model,Trial.legal]
  constructor
  · rintro ⟨b,h,rfl⟩
    by_cases eq : a.history.1 = p.key
    · exact Or.inl ⟨eq,h⟩
    · exact Or.inr ⟨eq,h⟩
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact ⟨a,h,rfl⟩

theorem matched (p : Trial) (a : Input) (h : p.good a = true) :
    p.applyRules a ≠ [] ∧ p.applyRules a = p.independent a ∧
    ∀ z ∈ p.applyRules a, z.length = p.width ∧ p.invariant a z = true := by
  simp only [Trial.good,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true] at h
  obtain ⟨⟨⟨_,ne⟩,agree⟩,shape⟩ := h
  refine ⟨?_,agree,shape⟩
  intro empty
  rw [empty] at ne
  contradiction

end Obligations.Audit.SubjectB.Dockets
