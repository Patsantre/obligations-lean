import Audit.ProperPerformanceConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookRanks
open Consistency Composition

open ProperPerformance ProperPerformanceConsistency
/- С. 37–38. Здесь каждый источник задаёт точное значение для одного
вопроса. Юридическая применимость исходных требований уже установлена. -/
inductive Source where
  | terms | statute | otherAct | custom | usual
  deriving DecidableEq

def primarySource : Source → Bool
  | .custom | .usual => false
  | _ => true

variable {I : Type} {V : I → Type}
abbrev Sources (V : I → Type) := (i : I) → Source → Option (V i)
abbrev Tender (V : I → Type) := (i : I) → V i
variable (s : Sources V)

def rules : Standards I (Sigma V) (Tender V) where
  primary i r := ∃ src v, primarySource src = true ∧ s i src = some v ∧ r = ⟨i,v⟩
  supplementary i r := ∃ src v, primarySource src = false ∧ s i src = some v ∧ r = ⟨i,v⟩
  meets t r := t r.1 = r.2

def selected (i : I) (src : Source) (v : V i) :=
  s i src = some v ∧ (primarySource src = true ∨ ∀ j, primarySource j = true → s i j = none)

theorem no_primary (i : I) : (¬ ∃ r, (rules s).primary i r) ↔
    ∀ src, primarySource src = true → s i src = none := by
  constructor
  · intro no src h
    cases e : s i src with
    | none => rfl
    | some v => exact False.elim (no ⟨_,src,v,h,e,rfl⟩)
  rintro h ⟨_,src,v,m,e,_⟩
  rw [h src m] at e
  cases e

theorem proper_exact (t : Tender V) : (rules s).Proper t ↔
    ∀ i src v, selected s i src v → t i = v := by
  constructor
  · intro h i src v e
    by_cases p : primarySource src = true
    · exact h i ⟨i,v⟩ (.inl ⟨src,v,p,e.1,rfl⟩)
    exact h i ⟨i,v⟩ (.inr ⟨(no_primary s i).mpr (e.2.resolve_left p),
      src,v,Bool.eq_false_iff.mpr p,e.1,rfl⟩)
  rintro h i _ (⟨src,v,m,e,rfl⟩|⟨no,src,v,_,e,rfl⟩)
  · exact h i src v ⟨e,.inl m⟩
  exact h i src v ⟨e,.inr ((no_primary s i).mp no)⟩

theorem covered_exact : Covered (rules s) ↔ ∀ i, ∃ src v, s i src = some v := by
  constructor
  · intro h i
    obtain ⟨_,⟨src,v,_,e,_⟩|⟨src,v,_,e,_⟩⟩ := h i <;> exact ⟨src,v,e⟩
  intro h i
  obtain ⟨src,v,e⟩ := h i
  cases m : primarySource src
  · exact ⟨_,.inr ⟨src,v,m,e,rfl⟩⟩
  exact ⟨_,.inl ⟨src,v,m,e,rfl⟩⟩

def clash := ∃ i j k v w, selected s i j v ∧ selected s i k w ∧ v ≠ w

theorem feasible (fallback : Tender V) : (∃ t, (rules s).Proper t) ↔ ¬ clash s := by
  constructor
  · rintro ⟨t,h⟩ ⟨i,j,k,v,w,a,b,ne⟩
    have e := (proper_exact _ _).mp h
    exact ne ((e i j v a).symm.trans (e i k w b))
  intro no
  have pick (i : I) : ∃ v, ∀ j w, selected s i j w → v = w := by
    by_cases h : ∃ j v, selected s i j v
    · obtain ⟨j,v,p⟩ := h
      exact ⟨v,fun k w q => Classical.byContradiction fun ne => no ⟨i,j,k,v,w,p,q,ne⟩⟩
    exact ⟨fallback i,fun k w q => False.elim (h ⟨k,w,q⟩)⟩
  exact ⟨fun i => (pick i).choose,(proper_exact _ _).mpr fun i => (pick i).choose_spec⟩

end Obligations.Audit.BookRanks
