import Audit.BookSparseTable
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

noncomputable def tests (ok : sound base) (i : I) :
    FiniteCharacter.Tests (holds rows keep base i) := by
  let b := (Q) i
  have v := (rows i).valid
  by_cases pin : pinned keep b
  · have found : ∃ x, Legal b x ∧ base b = put b x := ok b v
    let x := found.choose
    refine FiniteCharacter.single _ [recordAt rows i x] ?_
    intro o
    constructor
    · rintro ⟨y,_,forced,ext⟩
      have eq : y = x := put_inj ((forced pin).symm.trans found.choose_spec.2)
      exact ⟨_,.head _,eq ▸ ext⟩
    rintro ⟨r,m,e⟩
    have eq : r = recordAt rows i x := by simpa using m
    subst r
    exact ⟨x,found.choose_spec.1,fun _ => found.choose_spec.2,e⟩
  have flex : LocalVariants.fixed b.q ≠ true := fun h => pin (.inr h)
  letI := Classical.propDecidable
  let xs := (LocalVariants.candidates b.q b.args b.facts).filter fun x => decide (Legal b x)
  refine FiniteCharacter.single _ (xs.map (recordAt rows i)) ?_
  intro o
  constructor
  · rintro ⟨x,w,_,e⟩
    have m : x ∈ xs := List.mem_filter.mpr
      ⟨LocalVariants.variable_cases _ flex b.args b.facts x w,decide_eq_true w⟩
    exact ⟨_,List.mem_map.mpr ⟨x,m,rfl⟩,e⟩
  rintro ⟨r,m,e⟩
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  have legal : Legal b x := of_decide_eq_true (List.mem_filter.mp h).2
  exact ⟨x,legal,fun z => (pin z).elim,e⟩

end Obligations.Audit.BookFill.Sparse
