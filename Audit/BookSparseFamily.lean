import Audit.BookSparseWitness
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable {T : Type} {r : Profile}

variable (plans : I → Fragment K V T r) (keep : Question → Prop) (base : Question → Reply)

abbrev Index := (i : I) × Line (plans i)
noncomputable def entries (z : Index plans) := line (plans z.1) z.2
def runs (g : Question → Reply) (o : Ledger V T) :=
  ∀ i b, (plans i).scope b → explains (plans i) b o g

def joined :=
  ∃ g o, sound g ∧ (∀ q, keep q → g q = base q) ∧ runs plans g o

theorem joined_exact :
    joined plans keep base ↔ unified (entries plans) keep base := by
  constructor
  · rintro ⟨g,o,h,e,all⟩
    refine ⟨g,o,h,e,?_⟩
    rintro ⟨i,⟨b,hb⟩,j,on⟩ _
    exact (explain_exact _ _ _ _ hb).mp (all i b hb) j on
  rintro ⟨g,o,h,e,all⟩
  refine ⟨g,o,h,e,?_⟩
  intro i b hb
  exact (explain_exact _ _ _ _ hb).mpr fun j on => all ⟨i,⟨b,hb⟩,j,on⟩ trivial

theorem all_histories (ok : sound base) :
    joined plans keep base ↔
      ∀ ids : List (Index plans), solves (entries plans) keep base (fun z => z ∈ ids) :=
  (joined_exact ..).trans (compact _ _ _ ok)

theorem realized {g : Question → Reply} {o : Ledger V T} (h : runs plans g o) (i : I) :
    works (plans i).refs (plans i).plan (plans i).scope r := by
  refine ⟨(plans i).localOK,?_⟩
  rintro ⟨u,c,k,v⟩ ⟨hb,e⟩
  change v = r at e
  subst v
  obtain ⟨y,w,_⟩ := h i ⟨u,c,k,()⟩ hb
  exact ⟨y,w⟩

end Obligations.Audit.BookFill.Sparse
