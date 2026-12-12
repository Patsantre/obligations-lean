import Obligations.Consistency

namespace Obligations.Consistency

/-- Две модели применяются к одной истории и трактовке. Каждая получает свою
проекцию фактов; срез и момент осведомлённости сохраняются в обеих проекциях. -/
structure Projection (H R J S : Type) where
  facts : H → J
  reading : R → S

def Projection.apply (p : Projection H R J S) (a : Assessment H R) : Assessment J S :=
  ⟨p.facts a.history,a.cut,a.knownThrough,p.reading a.reading⟩

instance : CoeFun (Projection H R J S) (fun _ => Assessment H R → Assessment J S) :=
  ⟨Projection.apply⟩

def Projection.identity : Projection H R H R := ⟨id,id⟩

namespace Composition
variable {H R HL RL HR RR NL CL FL OL NR CR FR OR : Type}
variable (l : Model HL RL NL CL FL OL) (r : Model HR RR NR CR FR OR)
variable (left : Projection H R HL RL) (right : Projection H R HR RR)
variable (agree : Assessment H R → OL → OR → Prop)

/-- Условие связи проверяет общие величины в исходах, включая случаи, когда
разные главы выражают их в разных типах. -/
def model : Model H R (Sum NL NR) (Sum CL CR) (Sum FL FR) (OL × OR) where
  admissible a := l.admissible (left a) ∧ r.admissible (right a)
  possible a o := l.possible (left a) o.1 ∧ r.possible (right a) o.2 ∧ agree a o.1 o.2
  derives a n c f := match n,c,f with
    | .inl n,.inl c,.inl f => l.derives (left a) n c f
    | .inr n,.inr c,.inr f => r.derives (right a) n c f
    | _,_,_ => False
  satisfies o c f := match c,f with
    | .inl c,.inl f => l.satisfies o.1 c f
    | .inr c,.inr f => r.satisfies o.2 c f
    | _,_ => False
  gap a c := match c with
    | .inl c => l.gap (left a) c
    | .inr c => r.gap (right a) c

def Witness (m : Model H R N C F O) (a : Assessment H R) (o : O) :=
  m.possible a o ∧ ∀ n c f, m.derives a n c f → m.satisfies o c f

theorem witness_iff (a : Assessment H R) (o : OL × OR) :
    Witness (model l r left right agree) a o ↔
      Witness l (left a) o.1 ∧ Witness r (right a) o.2 ∧ agree a o.1 o.2 := by
  constructor
  · rintro ⟨⟨px,py,ok⟩,all⟩
    exact ⟨⟨px,fun n c f => all (.inl n) (.inl c) (.inl f)⟩,
      ⟨py,fun n c f => all (.inr n) (.inr c) (.inr f)⟩,ok⟩
  · rintro ⟨⟨px,lawsx⟩,⟨py,lawsy⟩,ok⟩
    refine ⟨⟨px,py,ok⟩,?_⟩
    intro n c f d
    cases n <;> cases c <;> cases f <;> first | exact lawsx _ _ _ d | exact lawsy _ _ _ d | exact False.elim d

theorem joint_iff :
    JointlyRealizable (model l r left right agree) ↔
      ∀ a, l.admissible (left a) → r.admissible (right a) →
        ∃ x y, Witness l (left a) x ∧ Witness r (right a) y ∧ agree a x y := by
  constructor
  · intro h a hl hr
    obtain ⟨o,w⟩ := h a ⟨hl,hr⟩
    exact ⟨o.1,o.2,(witness_iff ..).mp w⟩
  · intro h a ⟨hl,hr⟩
    obtain ⟨x,y,w⟩ := h a hl hr
    exact ⟨(x,y),(witness_iff ..).mpr w⟩

theorem joint_of_agreement (jl : JointlyRealizable l) (jr : JointlyRealizable r)
    (link : ∀ a x y, l.admissible (left a) → r.admissible (right a) →
      l.possible (left a) x → r.possible (right a) y → agree a x y) :
    JointlyRealizable (model l r left right agree) := by
  apply (joint_iff ..).mpr
  intro a hl hr
  obtain ⟨x,px,lx⟩ := jl _ hl
  obtain ⟨y,py,ly⟩ := jr _ hr
  exact ⟨x,y,⟨px,lx⟩,⟨py,ly⟩,link a x y hl hr px py⟩

end Composition

/-- Допустимые значения одной целочисленной величины образуют интервал. -/
def NatInterval (p : Nat → Prop) : Prop :=
  ∀ l m u, l ≤ m → m ≤ u → p l → p u → p m

/-- Для интервалов с общей конечной верхней границей достаточно попарного
пересечения. Семейство условий может быть бесконечным. -/
theorem shared_nat_of_pairs {I : Type} (p : I → Nat → Prop) (cap : Nat)
    (convex : ∀ i, NatInterval (p i))
    (pairs : ∀ i j, ∃ v, v ≤ cap ∧ p i v ∧ p j v) :
    ∃ v, v ≤ cap ∧ ∀ i, p i v := by
  induction cap with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun i => ?_⟩
    obtain ⟨v,h,ok,_⟩ := pairs i i
    rwa [show v = 0 by omega] at ok
  | succ cap ih =>
    by_cases all : ∀ i, p i (cap+1)
    · exact ⟨cap+1,Nat.le_refl _,all⟩
    · obtain ⟨k,missing⟩ := Classical.not_forall.mp all
      have lower (i : I) : ∃ v, v ≤ cap ∧ p i v := by
        obtain ⟨v,h,iok,kok⟩ := pairs i k
        have ne : v ≠ cap+1 := fun eq => missing (eq ▸ kok)
        exact ⟨v,by omega,iok⟩
      obtain ⟨v,h,every⟩ := ih (fun i j => by
        obtain ⟨w,hw,wi,wj⟩ := pairs i j
        by_cases small : w ≤ cap
        · exact ⟨w,small,wi,wj⟩
        · obtain ⟨a,ha,ai⟩ := lower i
          obtain ⟨b,hb,bj⟩ := lower j
          exact ⟨cap,Nat.le_refl _,convex i a cap w ha (by omega) ai wi,
            convex j b cap w hb (by omega) bj wj⟩)
      exact ⟨v,by omega,every⟩

/-- Для одного требования с ограниченным числовым исходом попарная
совместимость достаточна, если допустимые исходы и каждый вывод интервальны.
Существование исхода проверяется и в делах без применимых правил. -/
theorem joint_iff_compatible_intervals (m : Model H R N Unit F Nat)
    (bounds : ∀ a, m.admissible a → ∃ cap, ∀ v, m.possible a v → v ≤ cap)
    (existsOutcome : ∀ a, m.admissible a → ∃ v, m.possible a v)
    (domain : ∀ a, m.admissible a → NatInterval (m.possible a))
    (findings : ∀ a, m.admissible a → ∀ n f, m.derives a n () f →
      NatInterval (fun v => m.satisfies v () f)) :
    JointlyRealizable m ↔ Compatible m := by
  refine ⟨joint_implies_compatible m,?_⟩
  intro compat a valid
  obtain ⟨cap,upper⟩ := bounds a valid
  let I := { f : F // ∃ n, m.derives a n () f }
  let p : Option I → Nat → Prop
    | none,v => m.possible a v
    | some f,v => m.possible a v ∧ m.satisfies v () f.val
  have convex : ∀ i, NatInterval (p i) := by
    intro i
    cases i with
    | none => exact domain a valid
    | some f =>
      obtain ⟨n,d⟩ := f.property
      intro l t u lt tu left right
      exact ⟨domain a valid l t u lt tu left.1 right.1,
        findings a valid n f.val d l t u lt tu left.2 right.2⟩
  have both (f g : I) := compat a valid f.property.choose g.property.choose ()
    f.val g.val f.property.choose_spec g.property.choose_spec
  obtain ⟨v,_,all⟩ := shared_nat_of_pairs p cap convex (fun i j => by
    cases i with
    | none =>
      cases j with
      | none =>
        obtain ⟨w,ok⟩ := existsOutcome a valid
        exact ⟨w,upper w ok,ok,ok⟩
      | some g =>
        obtain ⟨w,ok,h,_⟩ := both g g
        exact ⟨w,upper w ok,ok,ok,h⟩
    | some f =>
      cases j with
      | none =>
        obtain ⟨w,ok,h,_⟩ := both f f
        exact ⟨w,upper w ok,⟨ok,h⟩,ok⟩
      | some g =>
        obtain ⟨w,ok,h,k⟩ := both f g
        exact ⟨w,upper w ok,⟨ok,h⟩,ok,k⟩)
  exact ⟨v,all none,fun n _ f d => (all (some ⟨f,n,d⟩)).2⟩

end Obligations.Consistency
