import Audit.BookLocalGlobalAnchor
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
local notation "P" => pin refs p tag r scope w
local notation "U" => patch refs p w

theorem copy (v : Vld) (ok : legal refs p tag r scope U)
    (b : A) (hb : scope b) (i : I) (on : p.active i b = true) (k : K) (z : V k)
    (x : Answer refs D (index refs i)) (e : pick refs p tag r U b (index refs i) = some x)
    (hit : p.write i x k = some z) (u : W) (h : P (⟨b,hb⟩,i) u) :
    u ⟨.inl k,tag b k⟩ = z := by
  obtain ⟨y,g,good,write⟩ := h.1 on
  have eq : p.write i x = p.write i y := by
    obtain ⟨l,f,j⟩ := ok b hb i on
    cases Option.some.inj (e.symm.trans f)
    cases ef : flexible refs (index refs i) with
    | false => exact fixed_write refs p r scope v b hb i on ef x y j good
    | true =>
      rw [patched,if_pos ef] at e
      have same : x = y := Option.some.inj (e.symm.trans ((h.2 ef).trans g))
      exact congrArg (p.write i) same
  rw [eq] at hit
  exact write k z hit

theorem clear (v : Vld) (h : BookHelly.pairs P) :
    ¬ collision refs p tag r scope U := by
  have ok := allowed _ _ _ _ _ v w h
  rintro ⟨k,t,x,y,⟨b,hb,tb,i,on,l,e,a⟩,⟨c,hc,tc,j,act,m,f,d⟩,ne⟩
  obtain ⟨u,g,z⟩ := h (⟨b,hb⟩,i) (⟨c,hc⟩,j)
  have one := copy refs p tag r scope w v ok b hb i on k x l e a u g
  have two := copy refs p tag r scope w v ok c hc j act k y m f d u z
  rw [tb] at one
  rw [tc] at two
  exact ne (one.symm.trans two)

theorem build (v : Vld) (h : BookHelly.pairs P) :
    Sol (collect refs p tag r scope U) :=
  publishable _ _ _ _ _ _ (allowed _ _ _ _ _ v w h) (clear _ _ _ _ _ w v h)

theorem certified_iff (inh : ∃ b, scope b) (on : Active) :
    Cert ↔ (Vld) ∧ ∃ u, BookHelly.pairs (pin refs p tag r scope u) := by
  rw [BookGround.exact _ _ _ _ _ inh on]
  constructor
  · rintro ⟨v,u,h⟩
    exact ⟨v,u,fun i j => ⟨u,⟨h _ i.1.property i.2,fun _ => rfl⟩,
      h _ j.1.property j.2,fun _ => rfl⟩⟩
  rintro ⟨v,u,h⟩
  exact ⟨v,_,build _ _ _ _ _ u v h⟩

end Obligations.Audit.BookLocalGlobal
