import Audit.BookGroundCompact
namespace Obligations.Audit.BookGround
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "A" => Assessment H Unit
local notation "M" => registry refs p (domain scope r)
local notation "L" => label refs p tag r
local notation "Req" => Subtype scope × I
local notation "Sol" => fits refs p tag r scope

def forces (xs : List (Req)) (k : K) (t : T) (law : V k → Prop) :=
  ∀ w, portion refs p tag r scope xs w → law (w ⟨.inl k,t⟩)

def avoid (k : K) (t : T) (law : V k → Prop) (j : K) (u : T) (v : V j) :=
  ∀ e : j = k, u = t → ¬ law (e ▸ v)

theorem avoid_iff (k : K) (t : T) (law : V k → Prop) (w : W) :
    obeys refs p (avoid k t law) w ↔ ¬ law (w ⟨.inl k,t⟩) := by
  constructor
  · exact fun h => h k t rfl rfl
  rintro h j u e l
  subst j; subst u
  exact h

theorem finite_reason (ok : ∀ b, scope b → validAt refs p b r)
    (k : K) (t : T) (law : V k → Prop) :
    (∀ w, Sol w → law (w ⟨.inl k,t⟩)) ↔ ∃ xs, forces refs p tag r scope xs k t law := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have e : ∃ w, Sol w ∧ obeys refs p (avoid k t law) w := by
      apply (constrained refs p tag r scope ok _).mpr
      intro xs
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨xs,?_⟩
      intro w fit
      exact Classical.byContradiction fun g => bad ⟨w,fit,(avoid_iff ..).mpr g⟩
    obtain ⟨w,g,q⟩ := e
    exact (avoid_iff ..).mp q (h w g)
  rintro ⟨xs,h⟩ w g
  exact h w fun q _ => g _ q.1.property q.2

theorem from_sources (k : K) (t : T) (law : V k → Prop) (alt : ∃ v, ¬ law v) :
    (∀ w, Sol w → law (w ⟨.inl k,t⟩)) ↔
      ∀ w, Sol w → ∃ v, publish refs p tag r scope w k t = some v ∧ law v := by
  constructor
  · intro h w s
    cases e : publish refs p tag r scope w k t with
    | some v =>
      have g := reports_value _ _ _ _ _ _ s _ _ _ ((publish_exact _ _ _ _ _ _ s _ _ _).mp e)
      exact ⟨v,rfl,g ▸ h w s⟩
    | none =>
      obtain ⟨v,no⟩ := alt
      obtain ⟨y,g,_,m⟩ := (free_exact _ _ _ _ _ _ s k t v).mpr (by simp [e])
      exact False.elim (no (m ▸ h y g))
  intro h w s
  obtain ⟨v,e,q⟩ := h w s
  rw [reports_value _ _ _ _ _ _ s _ _ _ ((publish_exact _ _ _ _ _ _ s _ _ _).mp e)]
  exact q
end Obligations.Audit.BookGround
