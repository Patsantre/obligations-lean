import Obligations.Consistency

/-!
Конечные семейства дел. Границы дела, факты, срез и трактовка задаются до вычисления.
Входом не служат ни полученное решение, ни ожидаемое значение.
Лист ведомости хранит совместно значения нескольких вопросов об одном деле.
Сопоставление двух проекций и проверка дополнительного условия выполняются ядром.
-/
namespace Obligations.Audit.Trial272

abbrev Record := List Nat
abbrev Outcomes := List Record
abbrev Input := Consistency.Assessment (String × List Nat) Nat

def hearing (key : String) (facts : List Nat) (cut seen reading : Nat) : Input :=
  ⟨(key,facts),⟨cut,0⟩,⟨seen,0⟩,reading⟩

def bit (x : Bool) : Nat := x.toNat
def on (n : Nat) : Bool := n != 0
def atDay (n : Nat) : Surety.Moment := ⟨n,0⟩
def one (z : Record) : Outcomes := [z]

structure Trial where
  key : String
  docket : List Input
  width : Nat
  applyRules : Input → Outcomes
  independent : Input → Outcomes
  invariant : Input → Record → Bool

inductive Route where | result | law

namespace Trial

def sheets (p : Trial) (a : Input) : Route → Outcomes
  | .result => p.applyRules a
  | .law => p.independent a

def legal (p : Trial) (a : Input) :=
  a.history.1 = p.key ∧ a ∈ p.docket

/-- Возможность определяется только предметной программой на фактах дела.
У второго способа вывода нет доступа к ведомости первого. -/
def model (p : Trial) : Consistency.Model (String × List Nat) Nat Route Nat Nat Record where
  admissible := p.legal
  possible a z := z ∈ p.applyRules a
  derives a r q n := q < p.width ∧ ∀ z ∈ p.sheets a r, z.get? q = some n
  satisfies z q n := z.get? q = some n
  gap a q := ∃ z ∈ p.applyRules a, ∃ u ∈ p.applyRules a, z.get? q ≠ u.get? q

def good (p : Trial) (a : Input) :=
  let rows := p.applyRules a
  a.history.1 == p.key && !rows.isEmpty && rows == p.independent a &&
    rows.all (fun z => z.length == p.width && p.invariant a z)

def Checked (p : Trial) : Prop :=
  2 ≤ p.width ∧ p.docket ≠ [] ∧ p.docket.all p.good = true

theorem results (p : Trial) (h : p.Checked) (a : Input) (v : a ∈ p.docket) :
    a.history.1 = p.key ∧ p.applyRules a ≠ [] ∧ p.applyRules a = p.independent a ∧
    ∀ z ∈ p.applyRules a, z.length = p.width ∧ p.invariant a z = true := by
  have g := List.all_eq_true.mp h.2.2 a v
  simp only [good,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true] at g
  obtain ⟨⟨⟨key,ne⟩,same⟩,all⟩ := g
  refine ⟨key,?_,same,all⟩
  intro empty
  rw [empty] at ne
  contradiction

theorem replay (p : Trial) (h : p.Checked) :
    p.docket.map p.applyRules = p.docket.map p.independent := by
  suffices aux : ∀ xs : List Input, (∀ a ∈ xs, a ∈ p.docket) →
      xs.map p.applyRules = xs.map p.independent from aux _ (fun _ v => v)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro incl
    have head := (p.results h x (incl x (by simp))).2.2.1
    have tail := ih (fun a mem => incl a (List.mem_cons_of_mem _ mem))
    simp [head,tail]

theorem populated (p : Trial) (h : p.Checked) : ∃ a, p.model.admissible a := by
  have ne := h.2.1
  cases e : p.docket with
  | nil => contradiction
  | cons a rest =>
    have mem : a ∈ p.docket := by simp [e]
    exact ⟨a,(p.results h a mem).1,mem⟩

theorem sound (p : Trial) (h : p.Checked) (a : Input) (ha : p.model.admissible a)
    (z : Record) (hz : p.model.possible a z) :
    p.invariant a z = true ∧
    ∀ r q n, p.model.derives a r q n → p.model.satisfies z q n := by
  obtain ⟨_,_,eq,all⟩ := p.results h a ha.2
  refine ⟨(all z hz).2,?_⟩
  intro r q n f
  apply f.2 z
  cases r with
  | result => exact hz
  | law => change z ∈ p.independent a; rw [← eq]; exact hz

theorem together (p : Trial) (h : p.Checked) : Consistency.JointlyRealizable p.model := by
  intro a ha
  have ne := (p.results h a ha.2).2.1
  cases e : p.applyRules a with
  | nil => contradiction
  | cons z rest =>
    have hz : p.model.possible a z := by change z ∈ p.applyRules a; simp [e]
    exact ⟨z,hz,(p.sound h a ha z hz).2⟩

theorem compatible (p : Trial) (h : p.Checked) : Consistency.Compatible p.model :=
  Consistency.joint_implies_compatible _ (p.together h)

theorem agree (p : Trial) (h : p.Checked) (a : Input) (ha : p.model.admissible a)
    (r s : Route) (q n m : Nat) (x : p.model.derives a r q n)
    (y : p.model.derives a s q m) : n = m := by
  obtain ⟨_,_,u,v⟩ := p.compatible h a ha r s q n m x y
  exact Option.some.inj (Eq.trans (Eq.symm u) v)

/-- Ни одна из двух проекций не даёт категорического ответа, если допустимые
версии расходятся. На каждом определённом вопросе ответ дают обе проекции. -/
theorem answers (p : Trial) (h : p.Checked) (a : Input) (ha : p.model.admissible a)
    (q : Nat) (hq : q < p.width) (r : Route) :
    (∃ n, p.model.derives a r q n) ↔ ¬ p.model.gap a q := by
  constructor
  · rintro ⟨n,f⟩ ⟨z,hz,u,hu,diff⟩
    exact diff (Eq.trans ((p.sound h a ha z hz).2 r q n f)
      (Eq.symm ((p.sound h a ha u hu).2 r q n f)))
  intro closed
  obtain ⟨z,hz,_⟩ := p.together h a ha
  obtain ⟨_,_,eq,all⟩ := p.results h a ha.2
  have len := (all z hz).1
  have present : ∃ n, z.get? q = some n := by
    cases e : z.get? q with
    | some n => exact ⟨n,rfl⟩
    | none =>
      have miss := List.get?_eq_none.mp e
      omega
  obtain ⟨n,en⟩ := present
  refine ⟨n,hq,?_⟩
  intro u hu
  have m : u ∈ p.applyRules a := by
    cases r with
    | result => exact hu
    | law => rw [eq]; exact hu
  have e : u.get? q = z.get? q :=
    Classical.byContradiction (fun d => closed ⟨u,m,z,hz,d⟩)
  exact Eq.trans e en

structure Verified (p : Trial) : Prop where
  inhabited : ∃ a, p.model.admissible a
  joint : Consistency.JointlyRealizable p.model
  consistent : Consistency.Compatible p.model
  determinate : ∀ a, p.model.admissible a → ∀ r s q n m, p.model.derives a r q n →
    p.model.derives a s q m → n = m
  accounts : ∀ a, p.model.admissible a → ∀ z, p.model.possible a z →
    p.invariant a z = true ∧ ∀ r q n, p.model.derives a r q n → p.model.satisfies z q n
  complete : ∀ a, p.model.admissible a → ∀ q, q < p.width → ∀ r,
    (∃ n, p.model.derives a r q n) ↔ ¬ p.model.gap a q

theorem verify (p : Trial) (h : p.Checked) : p.Verified :=
  ⟨p.populated h,p.together h,p.compatible h,p.agree h,p.sound h,p.answers h⟩
end Trial
end Obligations.Audit.Trial272
