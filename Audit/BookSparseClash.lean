import Audit.BookSparseRevisionAtlas
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

variable (g : Question → Reply) (q : Question)
noncomputable def undo (b : Question) : Reply := by
  letI := Classical.propDecidable
  exact if b = q then base b else g b

def clash (i j : I) :=
  ∃ (x : Value ((Q) i)) (y : Value ((Q) j)) (k : K) (u v : V k),
    Legal ((Q) i) x ∧ Legal ((Q) j) y ∧
    undo base g q ((Q) i) = put ((Q) i) x ∧ undo base g q ((Q) j) = put ((Q) j) y ∧
    (rows i).write x k = some u ∧ (rows j).write y k = some v ∧ u ≠ v

theorem direct (ok : sound base) (law : sound g)
    {o : ParagraphFields.Outcome K V} (all : ∀ i, agrees (rows i) g o)
    (best : minimalChange rows base g) :
    g q ≠ base q ↔ ∃ i j, ((Q) i = q ∨ (Q) j = q) ∧ clash rows base g q i j := by
  have old (i j) (x : Value ((Q) i)) (y : Value ((Q) j)) (k : K) (u v : V k)
      (a : g ((Q) i) = put ((Q) i) x) (b : g ((Q) j) = put ((Q) j) y)
      (l : (rows i).write x k = some u) (r : (rows j).write y k = some v) : u = v := by
    obtain ⟨z,_,e,left⟩ := all i
    obtain ⟨w,_,d,right⟩ := all j
    cases put_inj (a.symm.trans e)
    cases put_inj (b.symm.trans d)
    exact (left k u l).symm.trans (right k v r)
  constructor
  · intro neq
    have safe : sound (undo base g q) := by
      intro b v
      by_cases h : b = q
      · rw [show undo base g q b = base b from if_pos h]; exact ok b v
      rw [show undo base g q b = g b from if_neg h]; exact law b v
    have choose (i) := safe _ (rows i).valid
    let x := fun i => (choose i).choose
    have spec (i) := (choose i).choose_spec
    apply Classical.byContradiction
    intro no
    have pair (i j) : compatibleAt ((rows i).write (x i)) ((rows j).write (x j)) := by
      intro k u v l r
      by_cases h : (Q) i = q ∨ (Q) j = q
      · exact Classical.byContradiction fun ne => no ⟨i,j,h,_,_,k,u,v,
          (spec i).1,(spec j).1,(spec i).2,(spec j).2,l,r,ne⟩
      exact old i j _ _ k u v
        ((if_neg (fun e => h (.inl e))).symm.trans (spec i).2)
        ((if_neg (fun e => h (.inr e))).symm.trans (spec j).2) l r
    obtain ⟨out,good⟩ := merge o (fun i => (rows i).write (x i)) pair
    apply neq
    apply best _ out safe (fun i => ⟨_,(spec i).1,(spec i).2,good i⟩) _ q
    · exact if_pos rfl
    intro b e
    unfold saved undo
    split
    · rfl
    exact e
  rintro ⟨i,j,_,x,y,k,u,v,_,_,a,b,l,r,ne⟩ eq
  have same (z) : undo base g q z = g z := by
    unfold undo
    split
    · subst z; exact eq.symm
    rfl
  exact ne (old i j x y k u v ((same _).symm.trans a) ((same _).symm.trans b) l r)
end Revision
end Obligations.Audit.BookFill.Sparse
