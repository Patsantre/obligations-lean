import Audit.BookSparseCompact
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable {T : Type} {r : Profile}

structure Fragment (K : Type) (V : K → Type) (T : Type) (r : Profile) where
  I : Type
  C : Type
  E : Type
  H : Type
  refs : I → Reference C E
  plan : Plan refs H K V
  scope : Assessment H Unit → Prop
  localOK : ∀ b, scope b → validAt refs plan b r
  tag : Assessment H Unit → K → T

abbrev Cells (V : K → Type) (T : Type) (z : K × T) := V z.1
abbrev Ledger (V : K → Type) (T : Type) := ParagraphFields.Outcome (K × T) (Cells V T)

noncomputable def stampRow (tag : K → T) (x : ParagraphFields.Report K V) :
    ParagraphFields.Report (K × T) (Cells V T) := by
  letI := Classical.propDecidable
  exact fun z => if tag z.1 = z.2 then x z.1 else none

def atTag (o : Ledger V T) (tag : K → T) : ParagraphFields.Outcome K V :=
  fun k => o (k,tag k)

theorem stamped (tag : K → T) (x : ParagraphFields.Report K V) (o : Ledger V T) :
    extendsReport o (stampRow tag x) ↔ extendsReport (atTag o tag) x := by
  constructor
  · intro h k v e
    exact h (k,tag k) v (by simp [stampRow,e])
  rintro h ⟨k,t⟩ v hit
  by_cases e : tag k = t
  · subst t
    exact h k v (by simpa [stampRow] using hit)
  simp [stampRow,e] at hit

variable (p : Fragment K V T r) (b : Assessment p.H Unit)
local notation "D" => data (Fragment.refs p) (Fragment.plan p)
local notation "A" => assess b r
local notation "M" => registry (Fragment.refs p) (Fragment.plan p) (domain (Fragment.scope p) r)

def question (s : Slot p.refs) : Question :=
  ⟨number p.refs s,(D).args s,inputs p.refs D A s⟩

abbrev Line (p : Fragment K V T r) :=
  (b : Subtype p.scope) × {i : p.I // p.plan.active i b.val = true}

noncomputable def line (z : Line p) : Entry (K × T) (Cells V T) :=
  let i := z.2.val
  let ok := p.localOK _ z.1.property i z.2.property
  ⟨question p z.1.val (index p.refs i),
    fun x => stampRow (p.tag z.1.val) (p.plan.write i x),ok.1,
    fun x y a b e => congrArg (stampRow _) (ok.2 x y a b e)⟩

def explains (o : Ledger V T) (g : Question → Reply) :=
  ∃ y : RegistryIdentity.Result p.refs D,
    Witness M A y ∧ y.1 = atTag o (p.tag b) ∧
    ∀ i, p.plan.active i b = true →
      g (question p b (index p.refs i)) =
        ⟨number p.refs (index p.refs i),(D).args (index p.refs i),y.2 i⟩

end Obligations.Audit.BookFill.Sparse
