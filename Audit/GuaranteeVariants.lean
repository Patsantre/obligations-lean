import Audit.ConflictBound

namespace Obligations.Audit.GuaranteeVariants
open Consistency GuaranteeResponseConsistency.Liability IndependentGuarantee.GuarantorLiability
open ParagraphFields LocalVariants ConflictBound

theorem charge_iff (a : Assessment Account Unit) (o : Nat × Nat) :
    Composition.Witness chargeModel a o ↔ chargeModel.possible a o := by
  refine ⟨fun w => w.1,fun h => ⟨h,?_⟩⟩
  intro _ _ f rule
  cases f with
  | assessed n => exact ((charge_exact _ _).mp rule).2 _ h.1
  | balance n =>
    obtain ⟨x,hx,rfl⟩ := rule
    exact h.2.trans (congrArg (fun m => m - a.history.credited)
      (((charge_exact _ _).mp hx).2 _ h.1))
  | lowerBound n | upperBound n => exact rule _ h.1

/- Общий ключ определяет факты, дату и уже зачтённую сумму.
Каждое применение читает из одного исхода нужный ему набор полей. -/
section Shared
variable {K I : Type} [DecidableEq K]
abbrev Books (K : Type) := Outcome (K × Bool) (fun _ => Nat)

def fields (k : K) (showField : Bool → Bool) (x : Nat × Nat) :
    Report (K × Bool) (fun _ => Nat) := fun p =>
  if p.1 = k ∧ showField p.2 = true then some (if p.2 then x.2 else x.1) else none

def application (k : K) (showField : Bool → Bool) :
    Use (K → Account) Unit (K × Bool) (fun _ => Nat) :=
  ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,
    fun a => ⟨a.history k,a.cut,a.knownThrough,()⟩,fields k showField⟩

def book (out : K → Nat × Nat) : Books K :=
  fun p => if p.2 then (out p.1).2 else (out p.1).1

theorem shared (a : Assessment (K → Account) Unit) (key : I → K) (mask : I → Bool → Bool) :
    ∃ out : K → Nat × Nat,
      (∀ k, Composition.Witness chargeModel ⟨a.history k,a.cut,a.knownThrough,()⟩ (out k)) ∧
      (∀ k, book out (k,true) = book out (k,false) - (a.history k).credited) ∧
      ∀ i, accepts (application (key i) (mask i)) a (book out) := by
  have one (k : K) := charge_realizable ⟨a.history k,a.cut,a.knownThrough,()⟩ trivial
  let out := fun k => (one k).choose
  refine ⟨out,fun k => (one k).choose_spec,fun k => (one k).choose_spec.1.2,?_⟩
  intro i _
  refine ⟨out (key i),(one (key i)).choose_spec,?_⟩
  rintro ⟨k,b⟩ v eq
  change fields (key i) (mask i) (out (key i)) (k,b) = some v at eq
  unfold fields at eq
  split at eq
  · rename_i h
    have same : k = key i := h.1
    subst k
    exact Option.some.inj eq
  · contradiction

end Shared

/- Отрицательная проверка переноса. Три версии фактов ошибочно
объединяются по одному ключу. Это не три вывода из общей истории. -/
namespace Example
inductive View where | both | amount | balance
open View

def facts : View → Conduct
  | both => .unresolved
  | amount => .absenceOfIntentProved
  | balance => .intentional

def a : Assessment Unit Unit := ⟨(),⟨1,0⟩,⟨1,0⟩,()⟩
def input (i : View) : Assessment Account Unit :=
  ⟨⟨100,0,0,some 60,facts i,10⟩,a.cut,a.knownThrough,()⟩

def row (i : View) (x : Nat × Nat) : Report Bool (fun _ => Nat) :=
  match i with
  | both => fun b => some (if b then x.2 else x.1)
  | amount => fun b => if b then none else some x.1
  | balance => fun b => if b then some x.2 else none

def uses (i : View) : Use Unit Unit Bool (fun _ => Nat) :=
  ⟨⟨.security,21⟩,PUnit.unit,fun _ => True,fun _ => input i,row i⟩

theorem valid (i : View) : validUse (uses i) a := by
  intro _
  exact ⟨True.intro,fun x y _ _ (e : x = y) => congrArg (row i) e⟩

abbrev Ledger := Outcome Bool (fun _ => Nat)
def agrees (i : View) (o : Ledger) : Prop :=
  match i with
  | both => (o false = 60 ∨ o false = 100) ∧ o true = o false - 10
  | amount => o false = 60
  | balance => o true = 90

theorem exact_rows (i : View) (o : Ledger) : accepts (uses i) a o ↔ agrees i o := by
  change (True → ∃ x, Composition.Witness chargeModel (input i) x ∧ extendsReport o (row i x)) ↔ _
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,w,ext⟩ := h trivial
    have e : y = x - 10 := w.1.2
    cases i with
    | both =>
      have d : x = 60 ∨ x = 100 := w.1.1
      have l : o false = x := ext false x rfl
      have r : o true = y := ext true y rfl
      unfold agrees
      simpa only [l,r,e,and_true] using d
    | amount => exact (ext false x rfl).trans (show x = 60 from w.1.1)
    | balance =>
      have d : x = 100 := w.1.1
      exact (ext true y rfl).trans (e.trans (congrArg (fun n => n - 10) d))
  · intro h _
    cases i with
    | both =>
      refine ⟨(o false,o true),(charge_iff ..).mpr ⟨h.1,h.2⟩,?_⟩
      intro b v eq
      cases b <;> exact Option.some.inj eq
    | amount =>
      refine ⟨(60,50),(charge_iff ..).mpr ⟨rfl,rfl⟩,?_⟩
      intro b v eq
      cases b
      · exact Eq.trans (show o false = 60 from h) (Option.some.inj eq)
      · contradiction
    | balance =>
      refine ⟨(100,90),(charge_iff ..).mpr ⟨rfl,rfl⟩,?_⟩
      intro b v eq
      cases b
      · contradiction
      · exact Eq.trans (show o true = 90 from h) (Option.some.inj eq)

theorem covered : covers uses a [both] := by
  intro i _ h
  cases i with
  | both => exact .head _
  | amount | balance =>
    exfalso
    apply h
    intro _ u m x y w q
    apply congrArg u.encode
    apply Prod.ext
    · exact Eq.trans w.1.1 (Eq.symm q.1.1)
    · exact w.1.2.trans ((congrArg (fun n => n - 10) (Eq.trans w.1.1 (Eq.symm q.1.1))).trans q.1.2.symm)

def record (n k : Nat) : Ledger := fun b => if b then k else n

theorem pairs (i j : View) : ∃ o, accepts (uses i) a o ∧ accepts (uses j) a o := by
  simp only [exact_rows]
  cases i <;> cases j <;> first
    | (refine ⟨record 60 50,?_,?_⟩ <;> simp [agrees,record] <;> done)
    | (refine ⟨record 100 90,?_,?_⟩ <;> simp [agrees,record] <;> done)
    | (refine ⟨record 60 90,?_,?_⟩ <;> simp [agrees,record] <;> done)

theorem incompatible : ¬ ∃ o, ∀ i, accepts (uses i) a o := by
  rintro ⟨o,h⟩
  have eq : o true = o false - 10 := ((exact_rows ..).mp (h both)).2
  have l : o false = 60 := (exact_rows ..).mp (h amount)
  have r : o true = 90 := (exact_rows ..).mp (h balance)
  rw [l,r] at eq
  contradiction

example : bound uses a [both] = 3 := rfl
theorem triple : ∃ zs : List View, zs.length ≤ 3 ∧ ¬ fits uses a zs :=
  conflict uses a valid [both] covered incompatible

end Example
end Obligations.Audit.GuaranteeVariants
