import Audit.BookSparseArchive
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

def lock (s : Question → Prop) (q : Question) := required q ∨ s q

def inUse (ids : List I) (q : Question) := ∃ i ∈ ids, (Q) i = q

theorem restrict (ok : sound base) (s t : Question → Prop) (ids : List I)
    (sub : ∀ i ∈ ids, s ((Q) i) → t ((Q) i))
    (h : solves rows (lock required t) base (fun i => i ∈ ids)) :
    solves rows (lock required s) base (fun i => i ∈ ids) := by
  obtain ⟨g,o,safe,keep,all⟩ := h
  letI := Classical.propDecidable
  let f (q) := if inUse rows ids q then g q else base q
  refine ⟨f,o,?_,?_,?_⟩
  · intro q v
    dsimp only [f]
    split
    · exact safe q v
    exact ok q v
  · intro q fix
    dsimp only [f]
    split
    · rename_i used
      obtain ⟨i,m,rfl⟩ := used
      exact keep _ (fix.imp_right (sub i m))
    rfl
  intro i m
  obtain ⟨x,w,e,out⟩ := all i m
  exact ⟨x,w,(if_pos (show inUse rows ids ((Q) i) from ⟨i,m,rfl⟩)).trans e,out⟩

noncomputable def relevant (s : Question → Prop) (ids : List I) : List Question := by
  letI := Classical.propDecidable
  exact (ids.map (Q)).filter fun q => decide (s q)

theorem mem_relevant (s : Question → Prop) (ids : List I) (q : Question) :
    q ∈ relevant rows s ids ↔ inUse rows ids q ∧ s q := by
  simp [relevant,inUse,List.mem_filter,List.mem_map]

theorem finite_locks (ok : sound base) (s : Question → Prop) :
    unified rows (lock required s) base ↔
      ∀ ids : List I, solves rows (lock required (fun q => q ∈ relevant rows s ids))
        base (fun i => i ∈ ids) := by
  rw [compact _ _ _ ok]
  constructor
  · exact fun h ids => restrict rows required base ok _ s ids
      (fun _ _ m => ((mem_relevant ..).mp m).2) (h ids)
  exact fun h ids => restrict rows required base ok s _ ids
    (fun i m a => (mem_relevant ..).mpr ⟨⟨i,m,rfl⟩,a⟩) (h ids)
end Revision
end Obligations.Audit.BookFill.Sparse
