import Audit.BookSparseFragment
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable {T : Type} {r : Profile}

variable (p : Fragment K V T r) (b : Assessment p.H Unit)
local notation "D" => data (Fragment.refs p) (Fragment.plan p)
local notation "A" => assess b r
local notation "M" => registry (Fragment.refs p) (Fragment.plan p) (domain (Fragment.scope p) r)

variable (o : Ledger V T) (g : Question → Reply)

theorem explain_exact (hb : p.scope b) :
    explains p b o g ↔ ∀ i (h : p.plan.active i b = true),
      agrees (line p ⟨⟨b,hb⟩,⟨i,h⟩⟩) g o := by
  constructor
  · rintro ⟨y,w,e,law⟩ i active
    obtain ⟨x,hit,localW,ext⟩ := RegistryModel.projection _ _ _ _
      ((RegistryIdentity.witness ..).mp w).1 i active
    rw [e] at ext
    have answer := law i active
    rw [hit] at answer
    exact ⟨x,localW,answer,(stamped ..).mpr ext⟩
  intro all
  let assigned := fun s => decode (question p b s) (g (question p b s))
  have one (i) (on : p.plan.active i b = true) :
      ∃ x, assigned (index p.refs i) = some x ∧
        Witness (localAt p.refs D (index p.refs i)).model (inputs p.refs D A (index p.refs i)) x ∧
        extendsReport (atTag o (p.tag b)) (p.plan.write i x) ∧
        g (question p b (index p.refs i)) = put (question p b (index p.refs i)) x := by
    obtain ⟨x,w,eq,ext⟩ := all i on
    change g (question p b (index p.refs i)) = put (question p b (index p.refs i)) x at eq
    exact ⟨x,by simp only [assigned,eq,read_back],w,(stamped ..).mp ext,eq⟩
  have fit (s : Slot p.refs) (x : Answer p.refs D s) (hit : assigned s = some x)
      (i) (eq : index p.refs i = s) (on : (D).active i A = true) :
      extendsReport (atTag o (p.tag b)) ((D).write i (eq.symm ▸ x)) := by
    subst s
    obtain ⟨v,e,_,ext,_⟩ := one i on
    cases Option.some.inj (hit.symm.trans e)
    exact ext
  have assembled := RegistryIdentity.assemble p.refs D (domain p.scope r) A (atTag o (p.tag b))
    assigned (by
      rintro s ⟨i,rfl,on⟩
      obtain ⟨v,e,w,_⟩ := one i on
      exact ⟨v,e,w,fit _ _ e⟩)
  refine ⟨_,assembled,rfl,?_⟩
  intro i active
  obtain ⟨v,e,_,_,reply⟩ := one i active
  have on : (D).active i A = true := active
  simp only [on,if_true,e]
  exact reply

theorem gaps (i : p.I) :
    (∃ c, (M).gap A ⟨i,c⟩) ↔ p.plan.active i b = true ∧
      Universal.hasGap (question p b (index p.refs i)) := by
  constructor
  · rintro ⟨c,on,h⟩
    exact ⟨on,c,h⟩
  rintro ⟨on,c,h⟩
  exact ⟨c,on,h⟩

end Obligations.Audit.BookFill.Sparse
