import Audit.PerformanceCostConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookTerms
open Consistency Composition

open PerformanceCosts

/- С. 42–43. Только затраты на исполнение. Для каждой статьи расходы
отнесены к стороне после толкования и проверки применимости источника. -/
variable {I : Type}
abbrev Evidence (I : Type) := I → Source → Option Role
variable (data : Evidence I)

def assigns (i : I) (r : Role) :=
  (∃ s, data i s = some r) ∨ ((∀ s, data i s = none) ∧ r = .debtor)

def consistent (out : I → Role) := ∀ i r, assigns data i r → out i = r

def collision := ∃ i s t, data i s = some .debtor ∧ data i t = some .creditor

theorem always_assigned (i : I) : ∃ r, assigns data i r := by
  by_cases h : ∃ s r, data i s = some r
  · obtain ⟨s,r,e⟩ := h
    exact ⟨r,.inl ⟨s,e⟩⟩
  refine ⟨.debtor,.inr ⟨?_,rfl⟩⟩
  intro s
  cases e : data i s with
  | none => rfl
  | some r => exact False.elim (h ⟨s,r,e⟩)

theorem assignment_exact : (∃ out, consistent data out) ↔ ¬ collision data := by
  constructor
  · rintro ⟨out,h⟩ ⟨i,s,t,d,c⟩
    cases (h i _ (.inl ⟨s,d⟩)).symm.trans (h i _ (.inl ⟨t,c⟩))
  intro no
  let out i := (always_assigned data i).choose
  refine ⟨out,?_⟩
  intro i r hr
  have ho : assigns data i (out i) := (always_assigned data i).choose_spec
  rcases ho with ⟨s,e⟩|⟨a,b⟩ <;> rcases hr with ⟨t,f⟩|⟨c,d⟩
  · cases h : out i <;> cases r <;> rw [h] at e
    · exact False.elim (no ⟨i,s,t,e,f⟩)
    · exact False.elim (no ⟨i,t,s,f,e⟩)
  · cases (c s).symm.trans e
  · cases (a t).symm.trans f
  exact b.trans d.symm

theorem unique (x y : I → Role) (hx : consistent data x) (hy : consistent data y) : x = y := by
  funext i
  obtain ⟨r,e⟩ := always_assigned data i
  exact (hx i r e).trans (hy i r e).symm

theorem basis (out : I → Role) (h : consistent data out) (i : I) :
    (∀ s r, data i s = some r → out i = bearer .performing (.assigned s r)) ∧
    ((∀ s, data i s = none) → out i = bearer .performing .generalRule) :=
  ⟨fun s r e => h i r (.inl ⟨s,e⟩),fun none => h i _ (.inr ⟨none,rfl⟩)⟩

end Obligations.Audit.BookTerms
