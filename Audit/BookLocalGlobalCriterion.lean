import Audit.BookLocalGlobalPairs
namespace Obligations.Audit.BookLocalGlobal
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option quotPrecheck false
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
local notation "Sol" => BookGround.fits refs p tag r scope

open BookGround
local notation "Vld" => ∀ b, scope b → validAt refs p b r
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Cert" => certified refs p tag r scope

def localTests := (∃ b, scope b) ∧ (Active) ∧ (Vld) ∧
  ∃ u, BookHelly.pairs (pin refs p tag r scope u)

local notation "Tests" => localTests refs p tag r scope

theorem equivalent : Tests ↔ Cert := by
  constructor
  · rintro ⟨inh,on,v,h⟩
    exact (certified_iff _ _ _ _ _ inh on).mpr ⟨v,h⟩
  intro h
  exact ⟨h.1,h.2.1,(certified_iff _ _ _ _ _ h.1 h.2.1).mp h⟩

theorem complete (h : Tests) : JointlyRealizable M ∧ Compatible M :=
  let g := (equivalent ..).mp h
  ⟨g.2.2.2.1,g.2.2.2.2.1⟩

theorem fails (inh : ∃ b, scope b) (on : Active) (v : Vld) :
    ¬ Cert ↔ ∀ w, ∃ i j, ∀ u, pin refs p tag r scope w i u → ¬ pin refs p tag r scope w j u := by
  rw [certified_iff _ _ _ _ _ inh on,and_iff_right v]
  constructor
  · intro no w
    apply Classical.byContradiction
    intro bad
    exact no ⟨w,fun i j => Classical.byContradiction fun miss =>
      bad ⟨i,j,fun u hi hj => miss ⟨u,hi,hj⟩⟩⟩
  rintro h ⟨w,good⟩
  obtain ⟨i,j,bad⟩ := h w
  obtain ⟨u,a,b⟩ := good i j
  exact bad u a b

theorem replace (w u : W)
    (same : ∀ b, scope b → ∀ i, flexible refs (index refs i) = true →
      pick refs p tag r w b (index refs i) = pick refs p tag r u b (index refs i)) :
    pin refs p tag r scope w = pin refs p tag r scope u := by
  funext q x
  apply propext
  exact and_congr_right fun _ => forall_congr' fun h => by rw [same _ q.1.property _ h]

theorem fixedCount : (ParagraphReview.paragraphs.filter LocalVariants.fixed).length = 101 := rfl
theorem variableCount : (ParagraphReview.paragraphs.filter BookEnumerate.flexible).length = 4 := rfl

end Obligations.Audit.BookLocalGlobal
