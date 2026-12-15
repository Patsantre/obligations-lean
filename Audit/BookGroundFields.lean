import Audit.BookCoherenceCompact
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

abbrev Fields (K T : Type) (V : K → Type) := (k : K) → T → V k
abbrev Partial (K T : Type) (V : K → Type) := (k : K) → T → Option (V k)

def pick (w : W) (b : A) (s : Slot refs) : Option (Answer refs D s) :=
  w ⟨.inr s,L b (.inr s)⟩

def reports (w : W) (k : K) (t : T) (v : V k) :=
  ∃ b, scope b ∧ tag b k = t ∧ ∃ i, p.active i b = true ∧
    ∃ x, pick refs p tag r w b (index refs i) = some x ∧ p.write i x k = some v

def fits (w : W) := ∀ b, scope b → ∀ i, answers refs p tag r b i w

theorem reports_value (w : W) (ok : fits refs p tag r scope w) (k : K) (t : T) (v : V k)
    (h : reports refs p tag r scope w k t v) : w ⟨.inl k,t⟩ = v := by
  obtain ⟨b,hb,rfl,i,on,x,e,hit⟩ := h
  obtain ⟨y,g,_,writes⟩ := ok b hb i on
  change pick refs p tag r w b (index refs i) = some y at g
  cases Option.some.inj (e.symm.trans g)
  exact writes k v hit

noncomputable def publish (w : W) : Partial K T V := by
  letI := Classical.propDecidable
  exact fun k t => if ∃ v, reports refs p tag r scope w k t v then some (w ⟨.inl k,t⟩) else none

theorem publish_exact (w : W) (ok : fits refs p tag r scope w) (k : K) (t : T) (v : V k) :
    publish refs p tag r scope w k t = some v ↔ reports refs p tag r scope w k t v := by
  unfold publish
  split
  · rename_i h
    obtain ⟨u,h⟩ := h
    rw [reports_value _ _ _ _ _ _ ok _ _ _ h]
    exact ⟨fun e => Option.some.inj e ▸ h,fun g =>
      congrArg some ((reports_value _ _ _ _ _ _ ok _ _ _ h).symm.trans
        (reports_value _ _ _ _ _ _ ok _ _ _ g))⟩
  rename_i bad
  exact ⟨fun h => by contradiction,fun h => (bad ⟨v,h⟩).elim⟩

def rebuild (w : W) (u : Partial K T V) (fallback : Fields K T V) : W
  | ⟨.inl k,t⟩ => (u k t).getD (fallback k t)
  | ⟨.inr s,t⟩ => w ⟨.inr s,t⟩

theorem free (w : W) (ok : fits refs p tag r scope w) (fallback : Fields K T V) :
    fits refs p tag r scope (rebuild refs p w (publish refs p tag r scope w) fallback) := by
  intro b hb i on
  obtain ⟨x,e,valid,_⟩ := ok b hb i on
  refine ⟨x,e,valid,?_⟩
  intro k v h
  have g := (publish_exact _ _ _ _ _ _ ok k (tag b k) v).mpr ⟨b,hb,rfl,i,on,x,e,h⟩
  change (publish refs p tag r scope w k (tag b k)).getD _ = v
  rw [g]; rfl
end Obligations.Audit.BookGround
