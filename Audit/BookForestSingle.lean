import Audit.BookForestBags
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

local notation "Here" => fun i q : Req => q = i
def touches (q : Req) (c : KeyD) :=
  c = Src q ∨ ∃ w k t v, wrote refs p tag r scope q w k t v ∧ c = ⟨.inl k,t⟩
local notation "Use" => touches refs p tag r scope

theorem allKeys : includes refs p tag r scope (Here) (Use) := by
  rintro i q rfl
  exact ⟨.inl rfl,fun w k t v h => .inr ⟨w,k,t,v,h,rfl⟩⟩

theorem one (on : Active) (v : Vld) (base : W) : present (V := Cell) (Ask) := by
  intro q
  obtain ⟨x,eq,ok⟩ := BookLocalGlobal.generated refs p tag r scope v base
    q.1.val q.1.property q.2 (on _ q.1.property q.2)
  let w : W := BookLocalGlobal.selectLocal refs p base
  let u : W := fun c => match c with
    | ⟨.inl k,t⟩ => (p.write q.2 x k).getD (base ⟨.inl k,t⟩)
    | ⟨.inr j,t⟩ => w ⟨.inr j,t⟩
  refine ⟨u,fun _ => ⟨x,eq,ok,?_⟩⟩
  intro k a h
  change (p.write q.2 x k).getD _ = a
  change p.write q.2 x k = some a at h
  rw [h]
  rfl

theorem near : localRule (V := Cell) (Ask) (Use) := by
  intro i x y h eq
  exact localized refs p tag r scope (Here) (Use) (allKeys refs p tag r scope)
    i x y (by rintro q rfl; exact h) eq i rfl

theorem tree (inh : ∃ b, scope b) (on : Active) (v : Vld) (base : W)
    (f : Forest (Req)) (paths : connected f (Use)) (edge : supports (V := Cell) f (Ask) (Use)) :
    Cert := by
  obtain ⟨w,ok⟩ := join (V := Cell) f (Ask) (Use) paths (near refs p tag r scope)
    (one refs p tag r scope on v base) edge base
  exact (BookGround.exact refs p tag r scope inh on).mpr ⟨v,w,fun b hb i => ok (⟨b,hb⟩,i)⟩

theorem independent (inh : ∃ b, scope b) (on : Active) (v : Vld) (base : W)
    (privateKeys : ∀ k i j, (Use) i k → (Use) j k → i = j) : Cert := by
  let f : Forest (Req) := ⟨id,fun _ => 0,fun _ ne => (ne rfl).elim⟩
  apply tree refs p tag r scope inh on v base f
  · intro k i j a b
    cases privateKeys k i j a b
    exact .refl _
  exact fun _ e => (e rfl).elim

end Obligations.Audit.BookForest
