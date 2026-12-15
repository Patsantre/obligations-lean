import Audit.BookProfileJoint

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}
open LocalVariants IdentityCompact

structure Address (C E : Type) where
  claim : C
  event : E
  cut : Surety.Moment
  known : Surety.Moment

variable {J : Type} (whereAt : Paragraph → J → Address C E)

def refsAt (i : Paragraph × J) : Reference C E :=
  let loc := whereAt i.1 i.2
  ⟨i.1,loc.claim,loc.event,loc.cut,loc.known⟩

def block (js : List J) :=
  ParagraphReview.paragraphs.bind (fun p => js.map (fun j => (p,j)))

theorem member (p : Paragraph) (j : J) (js : List J) :
    (p,j) ∈ block js ↔ j ∈ js := by
  constructor
  · intro h
    obtain ⟨q,_,m⟩ := (Composition.member_bind ..).mp h
    obtain ⟨u,n,e⟩ := List.mem_map.mp m
    cases e
    exact n
  · exact fun m => (Composition.member_bind ..).mpr
      ⟨p,ParagraphReview.covers p,List.mem_map.mpr ⟨j,m,rfl⟩⟩

theorem length (js : List J) : (block js).length = 105 * js.length := by
  have aux (ps : List Paragraph) :
      (ps.bind fun p => js.map (fun j => (p,j))).length = ps.length * js.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      change (js.map (fun j => (p,j)) ++ (ps.bind fun q => js.map (fun j => (q,j)))).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact aux ParagraphReview.paragraphs

variable (d : Plan (refsAt whereAt) H K V) (scope : Assessment H Unit → Prop)

theorem registered_at (p : Paragraph) (j : J) :
    Specializes (RegistryModel.source (row (refsAt whereAt) (data _ d)) (p,j)).model
      (entry p).statement :=
  RegistryIdentity.registered _ _ _

def completeTest (r : Profile) (b : Assessment H Unit) (js : List J) (ks : List K) :=
  passesTest _ d r ⟨b,block js,ks⟩

theorem all_paragraphs (r : Profile) :
    works _ d scope r ↔
      ∀ b, scope b → ∀ js ks, completeTest whereAt d r b js ks := by
  rw [works_iff]
  constructor
  · exact fun h b ok js ks => h ⟨b,block js,ks⟩ ok
  · intro h t ok
    have sub (i : Paragraph × J) (m : i ∈ t.ids) : i ∈ block (t.ids.map Prod.snd) :=
      (member i.1 i.2 _).mpr (List.mem_map.mpr ⟨i,m,rfl⟩)
    obtain ⟨valid,w⟩ := h t.input ok (t.ids.map Prod.snd) t.fields
    exact ⟨fun i m => valid i (sub i m),monotone _ _ _ _ _ _ _ sub (fun _ m => m) w⟩

end Obligations.Audit.BookReadings
