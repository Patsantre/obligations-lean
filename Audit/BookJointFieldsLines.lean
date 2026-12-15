import Audit.BookJointFieldsLimit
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

noncomputable def line (q : Req) (x : Answer refs D (index refs q.2)) : Row :=
  liftLine refs p tag r q.1.val (IdentityCompact.recordAt refs D q.2 x)

noncomputable def view (w : W) (q : Req) : Row :=
  match BookGround.pick refs p tag r w q.1.val (index refs q.2) with
  | none => fun _ => none
  | some x => line refs p tag r scope q x

theorem trace (active : Active) (w : W) (ok : Sol w) (q : Req) :
    ∃ x, BookGround.pick refs p tag r w q.1.val (index refs q.2) = some x ∧
      Witness (localAt refs D (index refs q.2)).model (inputs refs D (assess q.1.val r) (index refs q.2)) x ∧
      view refs p tag r scope w q = line refs p tag r scope q x ∧
      extendsReport w (view refs p tag r scope w q) := by
  obtain ⟨x,e,h,g⟩ := ok q.1.val q.1.property q.2 (active _ q.1.property _)
  change BookGround.pick refs p tag r w q.1.val (index refs q.2) = some x at e
  have l : view refs p tag r scope w q = line refs p tag r scope q x := by simp [view,e]
  refine ⟨x,e,h,l,?_⟩
  rw [l]
  exact (lift_exact ..).mpr ((IdentityCompact.split ..).mpr ⟨g,fun _ => e⟩)

theorem bounded (active : Active) (valid : Valid) (q : Req) :
    ∃ xs : List (Row), ∀ w, Sol w → view refs p tag r scope w q ∈ xs := by
  have on := active _ q.1.property q.2
  have good := valid _ q.1.property q.2
  let u := row refs D q.2
  obtain ⟨ys,sound,cover⟩ := finite_witnesses u.number u.args (u.inputs (assess q.1.val r)) (good on).1
  refine ⟨ys.map (line refs p tag r scope q),?_⟩
  intro w ok
  obtain ⟨x,_,h,l,_⟩ := trace refs p tag r scope active w ok q
  obtain ⟨y,m,eq⟩ := cover x h
  rw [l]
  refine List.mem_map.mpr ⟨y,m,?_⟩
  unfold line
  rw [IdentityCompact.invariant refs D (assess q.1.val r) q.2 on good x y h (sound y m) eq]

end Obligations.Audit.BookJointFields
