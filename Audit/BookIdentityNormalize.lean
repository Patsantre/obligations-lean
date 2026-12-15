import Audit.BookIdentityChoice
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable {C E H K : Type} {V : K → Type} (refs : I → Reference C E)
  (d : Data refs H Profile K V) (dom : Assessment H Profile → Prop) (a : Assessment H Profile)

def normalized (y : RegistryIdentity.Result refs d) :=
  ∀ i, d.active i a = true → LocalVariants.fixed (number refs (index refs i)) = true →
    y.2 i = standard _ (d.args (index refs i)) (inputs refs d a (index refs i))

theorem normalize (valid : ∀ i, LocalVariants.validUse (row refs d i) a)
    (y : RegistryIdentity.Result refs d) (w : Witness (model refs d dom) a y) :
    ∃ z, Witness (model refs d dom) a z ∧ z.1 = y.1 ∧ normalized refs d a z := by
  let _ := Classical.propDecidable
  have all := RegistryIdentity.extract refs d dom a y w
  let response := fun s => if LocalVariants.fixed (number refs s) then
      standard _ (d.args s) (inputs refs d a s)
    else if h : used refs d a s then some (Classical.choose (all s h)) else none
  have ok (s) (usedS : used refs d a s) :
      ∃ x, response s = some x ∧ explains refs d a y.1 s x := by
    by_cases fix : LocalVariants.fixed (number refs s) = true
    · obtain ⟨i,rfl,on⟩ := usedS
      obtain ⟨x,wx,fit⟩ := all (index refs i) ⟨i,rfl,on⟩
      obtain ⟨v,eq,wv,same⟩ := standard_result _ (d.args (index refs i))
        (inputs refs d a (index refs i)) (valid i on).1 fix x wx
      refine ⟨v,(if_pos fix).trans eq,wv,?_⟩
      intro j e active
      have transfer (s : Slot refs) (e : index refs j = s)
          (x v : Answer refs d s)
          (hx : Witness (localAt refs d s).model (inputs refs d a s) x)
          (hv : Witness (localAt refs d s).model (inputs refs d a s) v)
          (same : LocalVariants.same (number refs s) (localAt refs d s).model (inputs refs d a s) x v) :
          d.write j (e.symm ▸ x) = d.write j (e.symm ▸ v) := by
        subst s
        exact (valid j active).2 x v hx hv same
      rw [← transfer _ e x v wx wv same]
      exact fit j e active
    simp only [response,if_neg fix,dif_pos usedS]
    exact ⟨_,rfl,Classical.choose_spec (all s usedS)⟩
  have result := RegistryIdentity.assemble refs d dom a y.1 response ok
  refine ⟨_,result,rfl,?_⟩
  intro i on fix
  simp only [response,on,if_true,fix]

end Obligations.Audit.BookFill.Identity
