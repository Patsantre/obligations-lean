import Audit.BookHellyFinite
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookCoherence
set_option quotPrecheck false
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I
local notation "Valid" => ∀ b, scope b → validAt refs p b r

def row (q : Req) (w : W) := answers refs p tag r q.1.val q.2 w
local notation "P" => row refs p tag r scope
local notation "A" => BookCoherence.uniform refs p tag r scope

theorem criterion (mix : W → W → W → W) (rule : stable (P) mix) :
    (A) ↔ (Valid) ∧ Nonempty (W) ∧ pairs (P) := by
  constructor
  · rintro ⟨v,w,h⟩
    exact ⟨v,⟨w⟩,fun i j => ⟨w,h _ i.1.property i.2,h _ j.1.property j.2⟩⟩
  rintro ⟨v,inh,pair⟩
  exact (BookCoherence.compact ..).mpr ⟨v,finite (P) mix rule inh pair⟩

theorem obstruction (mix : W → W → W → W) (v : Valid) (inh : Nonempty (W))
    (bad : ¬(A)) :
    (∃ i j, ∀ w, (P) i w → ¬ (P) j w) ∨
      ∃ i x y z, ((P) i x ∧ (P) i y ∨ (P) i y ∧ (P) i z ∨ (P) i z ∧ (P) i x) ∧
        ¬(P) i (mix x y z) := by
  apply Classical.byContradiction
  intro h
  have ok : pairs (P) := by
    intro i j
    apply Classical.byContradiction
    intro fail
    exact h (.inl ⟨i,j,fun w a b => fail ⟨w,a,b⟩⟩)
  have rule : stable (P) mix := by
    intro i x y z hit
    exact Classical.byContradiction fun miss => h (.inr ⟨i,x,y,z,hit,miss⟩)
  exact bad ((criterion _ _ _ _ _ mix rule).mpr ⟨v,inh,ok⟩)

end Obligations.Audit.BookHelly
