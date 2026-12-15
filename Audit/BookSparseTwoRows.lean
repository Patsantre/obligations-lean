import Audit.BookSparseLocalization
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

theorem tiny (ok : sound base) (fallback : ParagraphFields.Outcome K V)
    (ids : List I) (len : ids.length < 2) :
    solves rows required base (fun i => i ∈ ids) := by
  cases ids with
  | nil => exact ⟨base,fallback,ok,fun _ _ => rfl,by simp⟩
  | cons i ids =>
    cases ids with
    | nil =>
      obtain ⟨x,w,e⟩ := ok _ (rows i).valid
      let out := fun k => ((rows i).write x k).getD (fallback k)
      refine ⟨base,out,ok,fun _ _ => rfl,?_⟩
      intro j m
      have eq : j = i := by simpa using m
      subst j
      exact ⟨x,w,e,fun k v a => by simp [out,a]⟩
    | cons j js => simp at len; omega

theorem two_needed (ok : sound base) (fallback : ParagraphFields.Outcome K V)
    (g : Question → Reply) (q : Question) (ids : List I) (qs : List Question)
    (e : explanation rows base g q ids qs) : 2 ≤ ids.length :=
  Nat.le_of_not_gt fun lt => e.2.2.2.1 (tiny _ _ _ ok fallback ids lt)
end Revision
end Obligations.Audit.BookFill.Sparse
