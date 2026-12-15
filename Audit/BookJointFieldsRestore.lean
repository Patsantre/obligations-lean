import Audit.BookJointFieldsLines
namespace Obligations.Audit.BookJointFields
open ParagraphFields
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open Consistency Composition Paragraphs RegistryIdentity LocalVariants BookReadings BookCoherence
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "D" => data refs p
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I
local notation "Sol" => BookGround.fits refs p tag r scope
set_option quotPrecheck false
local notation "Row" => Report (BookCoherence.Key refs p T) (fun k => IdentityCompact.Cell refs D k.1)
local notation "Active" => ∀ b, scope b → ∀ i, p.active i b = true
local notation "Valid" => ∀ b, scope b → validAt refs p b r

theorem uniqueLine (active : Active) (valid : Valid) (q : Req) (w y : W)
    (ok : Sol w) (yes : Sol y) (ext : extendsReport w (view refs p tag r scope y q)) :
    view refs p tag r scope w q = view refs p tag r scope y q := by
  obtain ⟨x,e,a,l,_⟩ := trace refs p tag r scope active w ok q
  obtain ⟨z,_,b,m,_⟩ := trace refs p tag r scope active y yes q
  rw [m] at ext
  rw [l,m]
  have on := active _ q.1.property q.2
  have good := valid _ q.1.property q.2
  cases h : fixed (number refs (index refs q.2)) with
  | false =>
    have ez := ((IdentityCompact.split ..).mp ((lift_exact ..).mp ext)).2 h
    have eq : x = z := Option.some.inj (e.symm.trans ez)
    rw [eq]
  | true =>
    have eq := fixed_same _ h _ _ x z (good on).1 a b
    unfold line
    rw [IdentityCompact.invariant refs D (assess q.1.val r) q.2 on good x z a b eq]

theorem realize (active : Active) (valid : Valid) (g : (Req) → Row)
    (possible : ∀ xs, ∃ w, Sol w ∧ agrees xs g (view refs p tag r scope w)) :
    ∃ w, Sol w ∧ view refs p tag r scope w = g := by
  let pred := fun q : (Req) => fun w : W => extendsReport w (g q)
  have tests' : ∀ q, FiniteCharacter.Tests (pred q) := by
    intro q
    exact FiniteCharacter.single _ [g q] (by intro w; simp [pred])
  have fin : FiniteCharacter.finiteCases pred := by
    intro xs
    obtain ⟨w,ok,h⟩ := possible xs
    refine ⟨w,fun q m => ?_⟩
    dsimp only [pred]
    rw [h q m]
    exact (trace refs p tag r scope active w ok q).choose_spec.2.2.2
  obtain ⟨w,h⟩ := (FiniteCharacter.compact pred tests').mpr fin
  have one (q : Req) : ∃ y, Sol y ∧ g q = view refs p tag r scope y q := by
    obtain ⟨y,ok,eq⟩ := possible [q]
    exact ⟨y,ok,eq _ (.head _)⟩
  have good : Sol (fill refs p w) := by
    intro b hb i
    let q : Req := (⟨b,hb⟩,i)
    obtain ⟨y,ok,eq⟩ := one q
    obtain ⟨x,_,a,l,_⟩ := trace refs p tag r scope active y ok q
    have ext := h q
    dsimp only [pred] at ext
    rw [eq,l] at ext
    exact restore refs p tag r b (valid b hb) i w (fun _ => ⟨x,a,(lift_exact ..).mp ext⟩)
  refine ⟨_,good,funext fun q => ?_⟩
  obtain ⟨y,ok,eq⟩ := one q
  rw [eq]
  apply uniqueLine refs p tag r scope active valid q _ _ good ok
  have ext := h q
  dsimp only [pred] at ext
  rw [eq] at ext
  obtain ⟨x,_,a,l,_⟩ := trace refs p tag r scope active y ok q
  rw [l] at ext ⊢
  obtain ⟨wr,sel⟩ := (IdentityCompact.split ..).mp ((lift_exact ..).mp ext)
  apply (lift_exact ..).mpr
  apply (IdentityCompact.split ..).mpr
  refine ⟨wr,fun f => ?_⟩
  simp only [atHistory,fill,f,Bool.false_eq_true,if_false]
  exact sel f

end Obligations.Audit.BookJointFields
