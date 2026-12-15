import Audit.BookIdentityBoundary
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable {C E H K : Type} {V : K → Type} (refs : I → Reference C E)
  (d : Data refs H Profile K V) (domain : Assessment H Profile → Prop) (a : Assessment H Profile)

open ParagraphFields
theorem assignments (out : Result refs d) (w : Witness (model refs d domain) a out) :
    ∃ assigned : (s : Slot refs) → Option (Answer refs d s),
      (∀ i, d.active i a = true → out.2 i = assigned (index refs i)) ∧
      ∀ s, used refs d a s → ∃ x, assigned s = some x ∧ explains refs d a out.1 s x := by
  obtain ⟨base,assigned,eq⟩ := (witness _ _ _ _ _).mp w
  have each (i) (on : d.active i a = true) :
      ∃ x, assigned (index refs i) = some x ∧
        Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) x ∧
        extendsReport out.1 (d.write i x) := by
    obtain ⟨x,hit,localOk,fit⟩ := RegistryModel.projection _ _ _ _ base i on
    exact ⟨x,(eq i on).symm.trans hit,localOk,fit⟩
  have respect (s : Slot refs) (x : Answer refs d s) (h : assigned s = some x)
      (i) (same : index refs i = s) (on : d.active i a = true) :
      extendsReport out.1 (d.write i (same.symm ▸ x)) := by
    subst s
    obtain ⟨y,e,_,fit⟩ := each i on
    cases Option.some.inj (h.symm.trans e)
    exact fit
  refine ⟨assigned,eq,?_⟩
  rintro s ⟨i,rfl,on⟩
  obtain ⟨x,h,q,_⟩ := each i on
  exact ⟨x,h,q,respect _ _ h⟩

end Obligations.Audit.BookFill.Identity
