import Audit.BookForestJoin
namespace Obligations.Audit.BookForest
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

local notation "KeyD" => BookCoherence.Key refs p T
local notation "Cell" => fun k : KeyD => IdentityCompact.Cell refs (data refs p) k.1

local notation "Ask" => fun q : Req => answers refs p tag r q.1.val q.2
local notation "Src" => BookOptionCover.keyOf refs p tag r scope
variable {Q : Type} (f : Forest Q) (bag : Q → (Subtype scope × I) → Prop) (uses : Q → BookCoherence.Key refs p T → Prop)
local notation "Rule" => fun i w => ∀ q, bag i q → (Ask) q w

def includes := ∀ i q, bag i q → uses i (Src q) ∧
  ∀ w k t v, wrote refs p tag r scope q w k t v → uses i ⟨.inl k,t⟩

theorem localized (inc : includes refs p tag r scope bag uses) :
    localRule (V := Cell) (Rule) uses := by
  intro i x y ok eq q m on
  obtain ⟨z,e,h,g⟩ := ok q m on
  refine ⟨z,(eq _ (inc i q m).1).symm.trans e,h,?_⟩
  intro k v hit
  have used := (inc i q m).2 x k (tag q.1.val k) v ⟨rfl,on,z,e,h,hit⟩
  exact (eq _ used).symm.trans (g k v hit)

def retained (P : Q → W → Prop) := ∀ i x, P i x → (Rule) i x

theorem forest (inh : ∃ b, scope b) (on : Active) (v : Vld) (base : W)
    (cover : ∀ q, ∃ i, bag i q) (inc : includes refs p tag r scope bag uses)
    (paths : connected f uses) :
    Cert ↔ ∃ P : Q → W → Prop, retained refs p tag r scope bag P ∧
      localRule (V := Cell) P uses ∧ present (V := Cell) P ∧ supports (V := Cell) f P uses := by
  rw [BookGround.exact _ _ _ _ _ inh on]
  constructor
  · rintro ⟨_,w,ok⟩
    refine ⟨fun i x => ∀ k, uses i k → x k = w k,?_,?_,?_,?_⟩
    · intro i x eq
      exact localized refs p tag r scope bag uses inc i w x
        (fun q _ => ok _ q.1.property q.2) (fun k m => (eq k m).symm)
    · exact fun _ _ _ e a k m => (a k m).symm.trans (e k m)
    · exact fun _ => ⟨w,fun _ _ => rfl⟩
    exact fun _ _ _ e => ⟨w,fun _ _ => rfl,fun k m _ => e k m⟩
  rintro ⟨P,sub,loc,ne,step⟩
  obtain ⟨w,h⟩ := join (V := Cell) f P uses paths loc ne step base
  refine ⟨v,w,?_⟩
  intro b hb j
  obtain ⟨i,m⟩ := cover (⟨b,hb⟩,j)
  exact sub i w (h i) _ m

end Obligations.Audit.BookForest
