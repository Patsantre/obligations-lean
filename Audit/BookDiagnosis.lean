import Audit.BookGroundStrong
import Audit.BookJointChoiceCore
namespace Obligations.Audit.BookDiagnosis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open BookCoherence (World answers)
open ParagraphReview (paragraphs covers)
open BookJointChoice (mem_cat)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (scope : Assessment H Unit → Prop)
local notation "A" => Assessment H Unit
local notation "W" => World refs p T
local notation "Req" => Subtype scope × I

abbrev Group := List Paragraph

noncomputable def restrict (g : Group) : Plan refs H K V := by
  letI := Classical.propDecidable
  exact {p with active := fun i b => decide ((refs i).number ∈ g) && p.active i b}

def condition (r : Profile) (q : Req) (w : W) :=
  p.active q.2 q.1.val = true ∧
  LocalVariants.validUse (row refs (data refs p) q.2) (assess q.1.val r) ∧
  answers refs p tag r q.1.val q.2 w

def possible (r : Profile) (g : Group) :=
  ∃ w : W, ∀ q : Req, (refs q.2).number ∈ g → condition refs p tag scope r q w

def trial (xs : List (Req)) (r : Profile) (g : Group) :=
  ∃ w : W, ∀ q ∈ xs, (refs q.2).number ∈ g → condition refs p tag scope r q w

variable (r : Profile) (g : Group)
local notation "P" => restrict refs p g
local notation "Pass" => trial refs p tag scope
local notation "Full" => possible refs p tag scope

theorem active (b : A) (i : I) :
    (P).active i b = true ↔ (refs i).number ∈ g ∧ p.active i b = true := by
  simp [restrict]

theorem applies (b : A) (i : I) (w : W) :
    answers refs P tag r b i w ↔ ((refs i).number ∈ g → answers refs p tag r b i w) := by
  constructor
  · intro h mem on
    exact h ((active refs p g b i).mpr ⟨mem,on⟩)
  · intro h on
    have a := (active refs p g b i).mp on
    exact h a.1 a.2

theorem compact : Full r g ↔ ∀ xs, Pass xs r g := by
  constructor
  · rintro ⟨w,ok⟩ xs
    exact ⟨w,fun q _ => ok q⟩
  intro all
  have localOK (q : Req) (m : (refs q.2).number ∈ g) :
      p.active q.2 q.1.val = true ∧ LocalVariants.validUse (row refs (data refs p) q.2) (assess q.1.val r) := by
    obtain ⟨w,h⟩ := all [q]
    have e := h q (List.mem_cons_self ..) m
    exact ⟨e.1,e.2.1⟩
  have v : ∀ b, scope b → validAt refs P b r := by
    intro b hb i on
    have a := (active refs p g b i).mp on
    exact (localOK (⟨b,hb⟩,i) a.1).2 a.2
  have u : BookCoherence.uniform refs P tag r scope := by
    apply (BookCoherence.compact ..).mpr
    refine ⟨v,?_⟩
    intro xs
    obtain ⟨w,h⟩ := all xs
    exact ⟨w,fun q m => (applies refs p tag r g _ _ w).mpr (fun hit => (h q m hit).2.2)⟩
  obtain ⟨_,w,h⟩ := u
  refine ⟨w,?_⟩
  intro q m
  have ok := localOK q m
  exact ⟨ok.1,ok.2,(applies refs p tag r g _ _ w).mp (h _ q.1.property q.2) m⟩

theorem all105 (inh : ∃ b, scope b) :
    Full r paragraphs ↔ BookGround.certified refs p tag r scope := by
  constructor
  · rintro ⟨w,h⟩
    have a := fun b hb i => h (⟨b,hb⟩,i) (covers _)
    exact (BookGround.exact refs p tag r scope inh (fun b hb i => (a b hb i).1)).mpr
      ⟨fun b hb i => (a b hb i).2.1,w,fun b hb i => (a b hb i).2.2⟩
  · rintro ⟨_,on,v,_,_,⟨w,h,_⟩,_⟩
    exact ⟨w,fun q _ => ⟨on _ q.1.property q.2,v _ q.1.property q.2,h _ q.1.property q.2⟩⟩

end Obligations.Audit.BookDiagnosis
