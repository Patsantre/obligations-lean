import Audit.RegistryExtension

namespace Obligations.Audit.RegistryExtension
open Consistency Composition LocalVariants ParagraphFields RegistrySearch
variable {H R K I J : Type} {V : K → Type}
variable (old : I → Use H R K V) (added : J → Use H R K V)
variable (domain : Assessment H R → Prop) (a : Assessment H R)
variable (prior : RegistryModel.Result old)

def requirement : Sum I J → Outcome K V → Prop
  | .inl i => fun o => extendsReport o (record old prior i)
  | .inr j => accepts (added j) a

theorem finite (w : Witness (RegistryModel.model old domain) a prior)
    (valid : ∀ j, validUse (added j) a) :
    extendible old added domain a prior ↔
      ∀ ids : List (Sum I J), ∃ o, ∀ t ∈ ids, requirement old added a prior t o := by
  have tests (t : Sum I J) : FiniteCharacter.Tests (requirement old added a prior t) := by
    cases t with
    | inl i =>
      exact FiniteCharacter.single _ [record old prior i] (by intro o; simp [requirement])
    | inr j => exact LocalVariants.tests _ _ (valid j)
  rw [exact old added domain a prior w]
  apply Iff.trans _ (FiniteCharacter.compact _ tests)
  constructor
  · rintro ⟨o,l,r⟩
    refine ⟨o,?_⟩
    rintro (i|j)
    · exact l i
    exact r j
  rintro ⟨o,h⟩
  exact ⟨o,fun i => h (.inl i),fun j => h (.inr j)⟩

theorem obstruction (w : Witness (RegistryModel.model old domain) a prior)
    (valid : ∀ j, validUse (added j) a) :
    ¬ extendible old added domain a prior ↔
      ∃ ids : List (Sum I J), (∃ j, Sum.inr j ∈ ids) ∧
        ¬ ∃ o, ∀ t ∈ ids, requirement old added a prior t o := by
  rw [finite old added domain a prior w valid]
  constructor
  · intro no
    apply Classical.byContradiction
    intro impossible
    apply no
    intro ids
    apply Classical.byContradiction
    intro bad
    apply impossible
    refine ⟨ids,?_,bad⟩
    apply Classical.byContradiction
    intro none
    apply bad
    refine ⟨prior.1,?_⟩
    rintro (i|j) m
    · exact recorded old domain a prior w i
    exact False.elim (none ⟨j,m⟩)
  rintro ⟨ids,_,bad⟩ all
  exact bad (all ids)

def conservative :=
  ∀ a, domain a → ∀ prev, Witness (RegistryModel.model old domain) a prev →
    extendible old added domain a prev

theorem joint (base : JointlyRealizable (RegistryModel.model old domain))
    (step : conservative old added domain) :
    JointlyRealizable (RegistryModel.model (union old added) domain) := by
  intro t h
  obtain ⟨prev,w⟩ := base t h
  obtain ⟨full,all,_⟩ := step t h prev w
  exact ⟨full,all⟩

theorem retainsGap (i : I) (c : (RegistryModel.source old i).Claim) :
    (RegistryModel.model (union old added) domain).gap a ⟨.inl i,c⟩ ↔
    (RegistryModel.model old domain).gap a ⟨i,c⟩ := Iff.rfl

theorem preserveFixed (w : Witness (RegistryModel.model old domain) a prior)
    (change : ∃ full, Witness (RegistryModel.model (union old added) domain) a full)
    (rigid : ∀ i, validUse (old i) a)
    (fixedOld : ∀ i, (old i).applies a → fixed (old i).number = true) :
    extendible old added domain a prior := by
  obtain ⟨full,ok⟩ := change
  apply (exact old added domain a prior w).mpr
  refine ⟨full.1,fun i => ?_,fun j active => ?_⟩
  · by_cases on : (old i).applies a
    · obtain ⟨x,hx,l,_⟩ := RegistryModel.projection _ _ _ _ w i on
      obtain ⟨y,_,r,e⟩ := RegistryModel.projection _ _ _ _ ok (.inl i) on
      obtain ⟨valid,eq⟩ := rigid i on
      have same := fixed_same _ (fixedOld i on) _ _ _ _ valid l r
      rw [record,hx]
      change extendsReport full.1 ((old i).encode x)
      rw [eq x y l r same]
      exact e
    simp [record,(w.1 i).2 on,extendsReport]
  obtain ⟨x,_,localOk,ext⟩ := RegistryModel.projection _ _ _ _ ok (.inr j) active
  exact ⟨x,localOk,ext⟩

end Obligations.Audit.RegistryExtension
