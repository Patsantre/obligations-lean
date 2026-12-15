import Audit.RegistryIdentitySources

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)

variable (valid : ∀ i, validUse (row refs d i) a) (o : Outcome K V)

def repeated (s : Slot refs) :=
  ∃ i j, i ≠ j ∧ index refs i = s ∧ index refs j = s ∧
    d.active i a = true ∧ d.active j a = true

def compatibleCopies := ∀ s, repeated refs d a s → fixed (number refs s) = false →
  ∃ x, explains refs d a o s x

theorem reduced :
    (∃ locals, Witness (model refs d domain) a (o,locals)) ↔
      (∃ locals, Witness (RegistryModel.model (row refs d) domain) a (o,locals)) ∧
        compatibleCopies refs d a o := by
  constructor
  · rintro ⟨locals,h⟩
    refine ⟨⟨locals,((witness ..).mp h).1⟩,?_⟩
    rintro s ⟨i,_,_,eq,_,on,_⟩ _
    exact (extract refs d domain a (o,locals) h) s ⟨i,eq,on⟩
  rintro ⟨rows,check⟩
  have each := (RegistryModel.witness_iff _ _ _ _).mp rows
  apply (exact refs d domain a o).mpr
  intro s usedHere
  by_cases extra : repeated refs d a s ∧ fixed (number refs s) = false
  · exact check s extra.1 extra.2
  obtain ⟨i,rfl,on⟩ := usedHere
  obtain ⟨x,q,fit⟩ := each i on
  refine ⟨x,q,?_⟩
  intro j eq active
  by_cases sameIndex : i = j
  · subst j
    exact fit
  have repeatHere : repeated refs d a (index refs i) := ⟨i,j,sameIndex,rfl,eq,on,active⟩
  have rigid : fixed (number refs (index refs i)) = true := by
    cases f : fixed (number refs (index refs i)) with
    | true => rfl
    | false => exact False.elim (extra ⟨repeatHere,f⟩)
  have transport (t : Slot refs) (y : Answer refs d t)
      (w : Witness (localAt refs d t).model (inputs refs d a t) y)
      (fixedHere : fixed (number refs t) = true) (h : index refs j = t) :
      extendsReport o (d.write j (h.symm ▸ y)) := by
    subst t
    obtain ⟨z,v,ok⟩ := each j active
    obtain ⟨adm,inv⟩ := valid j active
    have e : d.write j y = d.write j z :=
      inv y z w v (fixed_same _ fixedHere _ _ _ _ adm w v)
    rw [e]
    exact ok
  exact transport _ x q rigid eq

def once := ∀ i j, d.active i a = true → d.active j a = true →
  (refs i).number = (refs j).number → (refs i).claim = (refs j).claim →
  (refs i).event = (refs j).event → (refs i).cut = (refs j).cut →
  (refs i).known = (refs j).known → i = j

theorem no_extra (unique : once refs d a) :
    (∃ locals, Witness (model refs d domain) a (o,locals)) ↔
      ∃ locals, Witness (RegistryModel.model (row refs d) domain) a (o,locals) := by
  rw [reduced refs d domain a valid o]
  refine and_iff_left ?_
  rintro s ⟨i,j,ne,rfl,h,active,on⟩ variableHere
  obtain ⟨p,c,e,t,k⟩ := (alternatives refs d i variableHere j).mp h.symm
  exact False.elim (ne (unique i j active on p c e t k))

theorem catalog_iff (refs : Paragraph → Reference C E)
    (d : Data refs H R K V) (numbered : ∀ p, (refs p).number = p)
    (ok : ∀ t, domain t → ∀ i, validUse (row refs d i) t) :
    JointlyRealizable (model refs d domain) ↔
      JointlyRealizable (RegistryModel.model (row refs d) domain) := by
  have onceEach (t : Assessment H R) : once refs d t :=
    fun i j _ _ h _ _ _ _ => (numbered i).symm.trans (h.trans (numbered j))
  constructor
  · intro joint t h
    obtain ⟨out,w⟩ := joint t h
    exact ⟨out,((witness ..).mp w).1⟩
  intro joint t h
  obtain ⟨⟨out,locals⟩,w⟩ := joint t h
  obtain ⟨answers,full⟩ := (no_extra refs d domain t (ok t h) out (onceEach t)).mpr ⟨locals,w⟩
  exact ⟨(out,answers),full⟩

end Obligations.Audit.RegistryIdentity
