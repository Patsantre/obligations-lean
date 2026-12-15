import Audit.BookSparseLocalization
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)
open BookSuretyPayment Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (prev : Selection)

def flexibleLocks (q : Question) :=
  protectedBy P rule q ∧ q.q ≠ paragraph .suit

noncomputable def proposed (f : Question → Reply) (u : Request) : Nat :=
  (decode (issue u) (f (issue u))).getD (prev u)

theorem unchanged_invalid (g : Question → Reply) (ok : sound base) (law : sound g)
    {o : ParagraphFields.Outcome K V} (all : ∀ i, agrees (rows i) g o)
    (best : minimalChange rows base g) (q : Question) (bad : ¬ Valid q) : g q = base q := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨ids,hit⟩ := (cause_exact _ _ _ _ ok law all best).mp ne
  obtain ⟨⟨i,_,e⟩,_⟩ := involved _ _ _ _ ok law all _ hit
  exact bad (e ▸ (rows i).valid)

theorem proposed_exact (g : Question → Reply) (law : sound g)
    (prior : ∀ q, ¬Valid q → g q = changeLaw prev base q) (u : Request) :
    g (issue u) = decisionOf (award (proposed prev g) u) := by
  by_cases v : Valid (issue u)
  · obtain ⟨n,w,hit⟩ := law _ v
    change Nat at n
    change g (issue u) = put (issue u) n at hit
    have eq : proposed prev g u = n := by
      unfold proposed
      rw [hit,read_back]
      rfl
    have b : minimum u ≤ n ∧ n ≤ maximum u := w.1
    rw [award,eq,Nat.max_eq_right b.1,Nat.min_eq_right b.2]
    exact hit
  have old := (prior _ v).trans (changed_issue ..)
  change g (issue u) = put (issue u) (award prev u) at old
  have eq : proposed prev g u = award prev u := by
    unfold proposed
    rw [old,read_back]
    rfl
  change g (issue u) = decisionOf (award prev u) at old
  rw [old]
  apply congrArg decisionOf
  unfold award
  rw [eq]
  unfold award
  omega
end Revision
end Obligations.Audit.BookFill.Sparse
