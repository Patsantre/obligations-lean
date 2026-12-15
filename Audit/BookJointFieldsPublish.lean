import Audit.BookJointFieldsConduct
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

noncomputable def wrote (q : Req) (w : W) (k : K) (t : T) (v : V k) :=
  view refs p tag r scope w q ⟨.inl k,t⟩ = some v

theorem evidence (active : Active) (w : W) (ok : Sol w)
    (k : K) (t : T) (v : V k) :
    BookGround.publish refs p tag r scope w k t = some v ↔
      ∃ q, wrote refs p tag r scope q w k t v := by
  rw [BookGround.publish_exact refs p tag r scope w ok]
  constructor
  · rintro ⟨b,hb,e,i,_,x,found,yes⟩
    refine ⟨(⟨b,hb⟩,i),?_⟩
    subst t
    simp [wrote,view,found,line,liftLine,label,IdentityCompact.recordAt]
    exact yes
  rintro ⟨q,h⟩
  obtain ⟨x,hit,_,l,_⟩ := trace refs p tag r scope active w ok q
  unfold wrote at h
  rw [l] at h
  by_cases e : tag q.1.val k = t
  · subst t
    exact ⟨_,q.1.property,rfl,_,active _ q.1.property q.2,x,hit,
      by simpa [line,liftLine,label,IdentityCompact.recordAt] using h⟩
  simp [line,liftLine,label,IdentityCompact.recordAt,Ne.symm e] at h

theorem retains (active : Active) (w : W) (ok : Sol w)
    (k : K) (t : T) (v : V k)
    (published : BookGround.publish refs p tag r scope w k t = some v) :
    ∃ q, ∀ y, Sol y → view refs p tag r scope w q = view refs p tag r scope y q →
      BookGround.publish refs p tag r scope y k t = some v := by
  obtain ⟨q,h⟩ := (evidence refs p tag r scope active w ok k t v).mp published
  refine ⟨q,fun y other eq => (evidence refs p tag r scope active y other k t v).mpr ⟨q,?_⟩⟩
  unfold wrote at h ⊢
  rwa [← eq]

def readers (k : K) (t : T) (qs : List (Req)) :=
  ∀ w, Sol w → ∀ v, BookGround.publish refs p tag r scope w k t = some v →
    ∃ q ∈ qs, wrote refs p tag r scope q w k t v

theorem agreeAt (active : Active) (k : K) (t : T) (qs : List (Req))
    (all : readers refs p tag r scope k t qs)
    (w y : W) (a : Sol w) (b : Sol y)
    (eq : agrees qs (view refs p tag r scope w) (view refs p tag r scope y)) :
    BookGround.publish refs p tag r scope w k t = BookGround.publish refs p tag r scope y k t := by
  have step (u s : W) (ok : Sol u) (other : Sol s)
      (h : agrees qs (view refs p tag r scope u) (view refs p tag r scope s))
      (v : V k) (e : BookGround.publish refs p tag r scope u k t = some v) :
      BookGround.publish refs p tag r scope s k t = some v := by
    obtain ⟨q,m,f⟩ := all u ok v e
    apply (evidence refs p tag r scope active s other k t v).mpr
    exact ⟨q,by unfold wrote; rw [← h q m]; exact f⟩
  cases e : BookGround.publish refs p tag r scope w k t with
  | some v => exact (step w y a b eq v e).symm
  | none =>
    cases h : BookGround.publish refs p tag r scope y k t with
    | none => rfl
    | some v =>
      have no := step y w b a (fun i m => (eq i m).symm) v h
      rw [e] at no
      contradiction

end Obligations.Audit.BookJointFields
