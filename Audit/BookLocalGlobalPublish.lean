import Audit.BookLocalGlobalLocal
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

variable (w : World refs p T)
noncomputable def collect : World refs p T := by
  letI := Classical.propDecidable
  rintro ⟨k,t⟩
  cases k with
  | inl k =>
    exact if h : ∃ v, reports refs p tag r scope w k t v then h.choose else w ⟨.inl k,t⟩
  | inr s => exact w ⟨.inr s,t⟩

theorem written (no : ¬ collision refs p tag r scope w) (k : K) (t : T) (v : V k)
    (h : reports refs p tag r scope w k t v) :
    collect refs p tag r scope w ⟨.inl k,t⟩ = v := by
  have hit : ∃ y, reports refs p tag r scope w k t y := ⟨v,h⟩
  have eq : hit.choose = v := Classical.byContradiction fun ne =>
    no ⟨k,t,_,_,hit.choose_spec,h,ne⟩
  simpa only [collect,dif_pos hit] using eq

theorem publishable (ok : legal refs p tag r scope w)
    (no : ¬ collision refs p tag r scope w) : Sol (collect refs p tag r scope w) := by
  intro b hb i on
  obtain ⟨x,e,s⟩ := ok b hb i on
  refine ⟨x,e,s,fun k v hit => ?_⟩
  exact written refs p tag r scope w no k (tag b k) v ⟨b,hb,rfl,i,on,x,e,hit⟩

theorem extension (ok : legal refs p tag r scope w) :
    (∃ u, Sol u ∧ retains refs p tag r scope w u) ↔ ¬ collision refs p tag r scope w := by
  constructor
  · rintro ⟨u,sol,same⟩ ⟨k,t,x,y,l,h,ne⟩
    have get (v : V k) (g : reports refs p tag r scope w k t v) :
        u ⟨.inl k,t⟩ = v := by
      obtain ⟨b,hb,a,i,on,z,e,hit⟩ := g
      exact reports_value _ _ _ _ _ u sol k t v
        ⟨b,hb,a,i,on,z,(same b hb i on).symm.trans e,hit⟩
    exact ne ((get x l).symm.trans (get y h))
  exact fun h => ⟨_,publishable _ _ _ _ _ w ok h,fun _ _ _ _ => rfl⟩

theorem necessary (sol : Sol w) :
    legal refs p tag r scope w ∧ ¬ collision refs p tag r scope w := by
  have h : legal refs p tag r scope w := by
    intro b hb i on
    obtain ⟨x,e,j,_⟩ := sol b hb i on
    exact ⟨x,e,j⟩
  exact ⟨h,(extension _ _ _ _ _ w h).mp ⟨w,sol,fun _ _ _ _ => rfl⟩⟩

end Obligations.Audit.BookLocalGlobal
