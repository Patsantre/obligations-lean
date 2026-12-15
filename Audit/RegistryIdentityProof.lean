import Audit.RegistryIdentityModel

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)

variable (o : Outcome K V)

theorem extract (out : Result refs d) (w : Witness (model refs d domain) a out) :
    common refs d a out.1 := by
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
  rintro s ⟨i,rfl,on⟩
  obtain ⟨x,h,q,_⟩ := each i on
  exact ⟨x,q,respect _ _ h⟩

theorem assemble (assigned : (s : Slot refs) → Option (Answer refs d s))
    (ok : ∀ s, used refs d a s → ∃ x, assigned s = some x ∧ explains refs d a o s x) :
    let locals := fun i => if d.active i a then assigned (index refs i) else none
    Witness (model refs d domain) a (o,locals) := by
  apply (witness _ _ _ _ _).mpr
  refine ⟨⟨?_,?_⟩,assigned,fun i h => if_pos h⟩
  · intro i
    refine ⟨fun on => ?_,fun off => if_neg off⟩
    obtain ⟨x,h,q,fit⟩ := ok _ ⟨i,rfl,on⟩
    exact ⟨x,(if_pos on).trans h,q.1,fit i rfl on⟩
  rintro _ _ _ ⟨i,n,c,f,rfl,rfl,on,rule,rfl⟩
  obtain ⟨x,h,q,_⟩ := ok _ ⟨i,rfl,on⟩
  exact ⟨x,(if_pos on).trans h,q.2 n c f rule⟩

theorem exact :
    (∃ locals, Witness (model refs d domain) a (o,locals)) ↔ common refs d a o := by
  constructor
  · rintro ⟨locals,h⟩
    exact extract refs d domain a (o,locals) h
  intro all
  letI := Classical.propDecidable
  let assigned := fun s => if h : used refs d a s then some (all s h).choose else none
  exact ⟨_,assemble refs d domain a o assigned fun s h =>
    ⟨_,dif_pos h,(all s h).choose_spec⟩⟩

theorem joint_iff : JointlyRealizable (model refs d domain) ↔
    ∀ t, domain t → ∃ result, common refs d t result := by
  constructor
  · intro joint t h
    obtain ⟨out,w⟩ := joint t h
    exact ⟨out.1,extract refs d domain t out w⟩
  intro all t h
  obtain ⟨result,fit⟩ := all t h
  obtain ⟨locals,w⟩ := (exact refs d domain t result).mpr fit
  exact ⟨(result,locals),w⟩

end Obligations.Audit.RegistryIdentity
