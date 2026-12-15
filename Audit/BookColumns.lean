import Audit.BookSourceScope
namespace Obligations.Audit.BookColumns
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
variable {I C E H K : Type} {V : K → Type}

structure Source (H K : Type) (V : K → Type) (p : Paragraph) where
  args : (entry p).schema.Parameters
  facts : H → (instanceAt p args).History
  report : (instanceAt p args).Outcome → Report K V

variable (refs : I → Reference C E)
structure Table (H K : Type) (V : K → Type) where
  source : (s : Slot refs) → Source H K V (number refs s)
  terms : C → E → Terms
  active : I → Assessment H Unit → Bool

variable (t : Table refs H K V) (b : Assessment H Unit) (r : Profile)

def plan : Plan refs H K V where
  args s := (t.source s).args
  facts s := (t.source s).facts
  terms := t.terms
  active := t.active
  write i := (t.source (index refs i)).report

abbrev book := data refs (plan refs t)

def accepts (o : Outcome K V) (i : I) :=
  t.active i b = true →
    ∃ x, Witness (localAt refs (book refs t) (index refs i)).model
      (inputs refs (book refs t) (assess b r) (index refs i)) x ∧
      extendsReport o ((t.source (index refs i)).report x)

theorem joint (o : Outcome K V) :
    common refs (book refs t) (assess b r) o ↔ ∀ i, accepts refs t b r o i := by
  constructor
  · intro all i on
    obtain ⟨x,w,fit⟩ := all (index refs i) ⟨i,rfl,on⟩
    exact ⟨x,w,fit i rfl on⟩
  rintro all s ⟨i,e,on⟩
  obtain ⟨x,w,fit⟩ := all i on
  have step (k : Slot refs) (y : Answer refs (book refs t) k)
      (ok : Witness (localAt refs (book refs t) k).model (inputs refs (book refs t) (assess b r) k) y)
      (h : extendsReport o ((t.source k).report y)) :
      explains refs (book refs t) (assess b r) o k y := by
    refine ⟨ok,?_⟩
    rintro j rfl _
    exact h
  subst s
  exact ⟨x,step _ x w fit⟩

theorem compatible (scope : Assessment H Unit → Prop) :
    works refs (plan refs t) scope r ↔
      ∀ a, scope a → validAt refs (plan refs t) a r ∧ ∃ o, ∀ i, accepts refs t a r o i := by
  constructor
  · rintro ⟨valid,all⟩ a h
    obtain ⟨out,w⟩ := all (assess a r) ⟨h,rfl⟩
    exact ⟨valid a h,out.1,(joint refs t a r _).mp (extract refs _ _ _ out w)⟩
  intro test
  refine ⟨fun a h => (test a h).1,?_⟩
  apply (RegistryIdentity.joint_iff _ _ _).mpr
  rintro ⟨u,c,k,v⟩ ⟨h,e⟩
  change v = r at e
  subst v
  obtain ⟨o,w⟩ := (test ⟨u,c,k,()⟩ h).2
  exact ⟨o,(joint refs t _ r o).mpr w⟩

end Obligations.Audit.BookColumns
