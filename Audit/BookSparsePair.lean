import Audit.BookSparseFamily
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

def compatibleAt (a b : ParagraphFields.Report K V) :=
  ∀ k x y, a k = some x → b k = some y → x = y

def possible (e : Entry K V) (x : Value e.ask) :=
  Legal e.ask x ∧ (keep e.ask → base e.ask = put e.ask x)

def aligned :=
  ∀ i j x y, possible keep base (rows i) x → possible keep base (rows j) y →
    ((Q) i = (Q) j → put ((Q) i) x = put ((Q) j) y) →
    compatibleAt ((rows i).write x) ((rows j).write y)

def robust :=
  ∀ g, sound g → (∀ b, keep b → g b = base b) →
    ∃ o, ∀ i, agrees (rows i) g o

theorem merge (fallback : ParagraphFields.Outcome K V)
    (rs : I → ParagraphFields.Report K V) (ok : ∀ i j, compatibleAt (rs i) (rs j)) :
    ∃ o, ∀ i, extendsReport o (rs i) := by
  letI := Classical.propDecidable
  let present (k : K) (x : V k) := ∃ i, rs i k = some x
  let o := fun k => if h : ∃ x, present k x then h.choose else fallback k
  refine ⟨o,?_⟩
  intro i k x e
  have found : ∃ v, present k v := ⟨x,i,e⟩
  obtain ⟨j,h⟩ := found.choose_spec
  exact (dif_pos found).trans (ok j i k _ _ h e)

theorem sufficient (fallback : ParagraphFields.Outcome K V)
    (ok : aligned rows keep base) : robust rows keep base := by
  intro g law eq
  have chosen (i) : ∃ x, possible keep base (rows i) x ∧ g ((Q) i) = put ((Q) i) x := by
    obtain ⟨x,w,e⟩ := law _ (rows i).valid
    exact ⟨x,⟨w,fun pin => (eq _ pin).symm.trans e⟩,e⟩
  let x := fun i => (chosen i).choose
  have spec (i) := (chosen i).choose_spec
  obtain ⟨o,fit⟩ := merge fallback (fun i => (rows i).write (x i)) fun i j =>
    ok i j _ _ (spec i).1 (spec j).1 fun e =>
      (spec i).2.symm.trans ((congrArg g e).trans (spec j).2)
  exact ⟨o,fun i => ⟨x i,(spec i).1.1,(spec i).2,fit i⟩⟩

theorem necessary (ok : sound base) (h : robust rows keep base) : aligned rows keep base := by
  intro i j x y a b same
  letI := Classical.propDecidable
  let f (z : Question) :=
    if (Q) i = z then put ((Q) i) x else if (Q) j = z then put ((Q) j) y else base z
  have safe : sound f := by
    intro z v
    dsimp only [f]
    split
    · subst z; exact ⟨x,a.1,rfl⟩
    split
    · subst z; exact ⟨y,b.1,rfl⟩
    exact ok _ v
  have fixed : ∀ z, keep z → f z = base z := by
    intro z pin
    dsimp only [f]
    split
    · subst z; exact (a.2 pin).symm
    split
    · subst z; exact (b.2 pin).symm
    rfl
  obtain ⟨o,all⟩ := h f safe fixed
  obtain ⟨u,_,e,fit⟩ := all i
  obtain ⟨v,_,d,ext⟩ := all j
  have first : f ((Q) i) = put ((Q) i) x := if_pos rfl
  have second : f ((Q) j) = put ((Q) j) y := by
    dsimp only [f]
    split
    · exact same (by assumption)
    exact if_pos rfl
  cases put_inj (first.symm.trans e)
  cases put_inj (second.symm.trans d)
  exact fun k m n l r => (fit k m l).symm.trans (ext k n r)

theorem robust_exact (ok : sound base) (fallback : ParagraphFields.Outcome K V) :
    robust rows keep base ↔ aligned rows keep base :=
  ⟨necessary _ _ _ ok,sufficient _ _ _ fallback⟩

end Obligations.Audit.BookFill.Sparse
