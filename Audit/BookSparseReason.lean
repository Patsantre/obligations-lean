import Audit.BookSparseMaximal
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

variable (g : Question → Reply) (q : Question)
def cause (ids : List I) :=
  ¬solves rows (lock (fun b => b = q) (fun b => b ∈ relevant rows (saved base g) ids))
    base (fun i => i ∈ ids)

theorem cause_exact (ok : sound base) (law : sound g)
    {o : ParagraphFields.Outcome K V} (all : ∀ i, agrees (rows i) g o)
    (best : minimalChange rows base g) :
    g q ≠ base q ↔ ∃ ids, cause rows base g q ids := by
  constructor
  · intro neq
    have bad : ¬unified rows (lock (fun b => b = q) (saved base g)) base := by
      rintro ⟨f,out,safe,keep,good⟩
      exact neq (best f out safe (fun i => good i trivial)
        (fun b h => keep b (.inr h)) q (keep q (.inl rfl)))
    exact Classical.not_forall.mp (mt (finite_locks _ _ _ ok _).mpr bad)
  rintro ⟨ids,bad⟩ eq
  apply bad
  refine ⟨g,o,law,?_,fun i _ => all i⟩
  rintro b (e|m)
  · exact e.symm ▸ eq
  exact ((mem_relevant ..).mp m).2

theorem involved (ok : sound base) (law : sound g)
    {o : ParagraphFields.Outcome K V} (all : ∀ i, agrees (rows i) g o)
    (ids : List I) (bad : cause rows base g q ids) :
    inUse rows ids q ∧ LocalVariants.fixed q.q ≠ true := by
  have fit : solves rows (fun b => b ∈ relevant rows (saved base g) ids)
      base (fun i => i ∈ ids) :=
    ⟨g,o,law,fun _ m => ((mem_relevant ..).mp m).2,fun i _ => all i⟩
  obtain ⟨w,good⟩ := to_sheet _ _ _ _ ok fit
  have need : ¬∀ i ∈ ids, (Q) i = q → LocalVariants.fixed ((Q) i).q = true := by
    intro h
    apply bad
    apply from_sheet _ _ _ _ ok w
    intro i m
    obtain ⟨x,v,pin,out⟩ := good i m
    refine ⟨x,v,?_,out⟩
    rintro ((e|mem)|fixed)
    · exact pin (.inr (h i m e))
    · exact pin (.inl mem)
    exact pin (.inr fixed)
  obtain ⟨i,no⟩ := Classical.not_forall.mp need
  obtain ⟨m,no⟩ := Classical.not_forall.mp no
  obtain ⟨e,ne⟩ := Classical.not_forall.mp no
  exact ⟨⟨i,m,e⟩,e ▸ ne⟩
end Revision
end Obligations.Audit.BookFill.Sparse
