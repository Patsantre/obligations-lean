import Audit.IdentityCompactProof

namespace Obligations.Audit.IdentityCompact
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (a : Assessment H R)
variable (domain : Assessment H R → Prop) (ok : ∀ i, validUse (row refs d i) a)

theorem whole :
    (∃ out, Witness (model refs d domain) a out) ↔ realizes refs d a (fun _ => True) := by
  constructor
  · rintro ⟨out,w⟩
    obtain ⟨base,assigned,eq⟩ := (RegistryIdentity.witness ..).mp w
    refine ⟨out.1,assigned,?_⟩
    intro i _ on
    obtain ⟨y,e,h,ext⟩ := RegistryModel.projection _ _ _ _ base i on
    exact ⟨y,(eq i on).symm.trans e,h,ext⟩
  · rintro ⟨o,x,h⟩
    apply Exists.intro _
    apply assemble refs d domain a o x
    rintro s ⟨i,rfl,on⟩
    obtain ⟨y,e,w,_⟩ := h i trivial on
    refine ⟨y,e,w,?_⟩
    have respect (s : Slot refs) (v : Answer refs d s) (eq : x s = some v)
        (j : I) (same : index refs j = s) (active : d.active j a = true) :
        extendsReport o (d.write j (same.symm ▸ v)) := by
      subst s
      obtain ⟨z,g,_,ext⟩ := h j trivial active
      cases Option.some.inj (eq.symm.trans g)
      exact ext
    exact respect _ _ e

def passes (ids : List I) := realizes refs d a (fun i => i ∈ ids)

theorem compact :
    (∃ out, Witness (model refs d domain) a out) ↔ ∀ ids, passes refs d a ids := by
  rw [whole,realizes_iff refs d a ok]
  simp only [true_implies]
  rw [FiniteCharacter.compact _ (tests refs d a ok)]
  exact forall_congr' fun ids => (realizes_iff refs d a ok (fun i => i ∈ ids)).symm

theorem joint_iff (valid : ∀ t, domain t → ∀ i, validUse (row refs d i) t) :
    JointlyRealizable (model refs d domain) ↔
      ∀ t, domain t → ∀ ids, passes refs d t ids :=
  forall_congr' fun t => forall_congr' fun h => compact refs d t domain (valid t h)

end Obligations.Audit.IdentityCompact
