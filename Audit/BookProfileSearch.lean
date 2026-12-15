import Audit.BookRegistry
import Audit.IdentityCompactWindow

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}
open LocalVariants IdentityCompact

def bits := [false,true]

def profiles : List Profile := bits.bind fun a => bits.bind fun b => bits.bind fun c =>
  bits.bind fun d => bits.bind fun e => bits.bind fun f => bits.map fun g =>
    ⟨a,b,c,d,e,f,g⟩

theorem size : profiles.length = 128 ∧ profiles.head? = some sarbash := ⟨rfl,rfl⟩

theorem exhaustive (r : Profile) : r ∈ profiles := by
  have bit (b : Bool) : b ∈ bits := by cases b <;> simp [bits]
  obtain ⟨a,b,c,d,e,f,g⟩ := r
  simp only [profiles,Composition.member_bind,List.mem_map]
  exact ⟨a,bit a,b,bit b,c,bit c,d,bit d,e,bit e,f,bit f,g,bit g,rfl⟩

def assess (b : Assessment H Unit) (r : Profile) : Assessment H Profile :=
  ⟨b.history,b.cut,b.knownThrough,r⟩

variable (refs : I → Reference C E) (d : Plan refs H K V)
  (scope : Assessment H Unit → Prop)

def domain (r : Profile) (a : Assessment H Profile) := scope (factsOnly a) ∧ a.reading = r

def validAt (b : Assessment H Unit) (r : Profile) :=
  ∀ i, validUse (row refs (data refs d) i) (assess b r)

def works (r : Profile) :=
  (∀ b, scope b → validAt refs d b r) ∧
  JointlyRealizable (registry refs d (domain scope r))

structure Test (H I K : Type) where
  input : Assessment H Unit
  ids : List I
  fields : List K

def passesTest (r : Profile) (t : Test H I K) :=
  (∀ i ∈ t.ids, validUse (row refs (data refs d) i) (assess t.input r)) ∧
  window refs (data refs d) (assess t.input r) t.ids t.fields

theorem works_iff (r : Profile) :
    works refs d scope r ↔ ∀ t, scope t.input → passesTest refs d r t := by
  constructor
  · rintro ⟨valid,joint⟩ t h
    have ok := valid _ h
    exact ⟨fun i _ => ok i,(finite_window refs _ _ (domain scope r) ok).mp
      (joint (assess t.input r) ⟨h,rfl⟩) t.ids t.fields⟩
  · intro test
    have valid (b) (h : scope b) : validAt refs d b r :=
      fun i => (test ⟨b,[i],[]⟩ h).1 i (.head _)
    refine ⟨valid,?_⟩
    rintro ⟨history,cut,known,reading⟩ ⟨h,e⟩
    change reading = r at e
    subst reading
    let b : Assessment H Unit := ⟨history,cut,known,()⟩
    exact (finite_window refs _ _ (domain scope r) (valid b h)).mpr
      (fun ids keys => (test ⟨b,ids,keys⟩ h).2)

end Obligations.Audit.BookReadings
