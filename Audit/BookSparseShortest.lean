import Audit.BookSparseReason
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

variable (g : Question → Reply) (q : Question)

theorem shortest {X : Type u} (p : List X → Prop) (xs : List X) (h : p xs) :
    ∃ ys, p ys ∧ ∀ zs, zs.length < ys.length → ¬p zs := by
  suffices ∀ n, ∀ xs : List X, xs.length = n → p xs →
      ∃ ys, p ys ∧ ∀ zs, zs.length < ys.length → ¬p zs from this _ xs rfl h
  intro n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    intro ls len hit
    by_cases small : ∃ zs, List.length zs < ls.length ∧ p zs
    · obtain ⟨zs,lt,yes⟩ := small
      exact ih _ (Nat.lt_of_lt_of_le lt (Nat.le_of_eq len)) zs rfl yes
    exact ⟨ls,hit,fun zs lt w => small ⟨zs,lt,w⟩⟩

def fails (ids : List I) (qs : List Question) :=
  ¬solves rows (lock (fun b => b = q) (fun b => b ∈ qs)) base (fun i => i ∈ ids)

def explanation (ids : List I) (qs : List Question) :=
  inUse rows ids q ∧ LocalVariants.fixed q.q ≠ true ∧
  (∀ a ∈ qs, inUse rows ids a ∧ saved base g a) ∧ fails rows base q ids qs ∧
  (∀ js : List I, js.length < ids.length → ¬cause rows base g q js) ∧
  (∀ ps : List Question, ps.length < qs.length →
    (∀ a ∈ ps, inUse rows ids a ∧ saved base g a) → ¬fails rows base q ids ps)

theorem explain (ok : sound base) (law : sound g)
    {o : ParagraphFields.Outcome K V} (all : ∀ i, agrees (rows i) g o)
    (best : minimalChange rows base g) (neq : g q ≠ base q) :
    ∃ ids qs, explanation rows base g q ids qs := by
  obtain ⟨ls,bad⟩ := (cause_exact rows base g q ok law all best).mp neq
  obtain ⟨ids,hit,minRows⟩ := shortest _ ls bad
  obtain ⟨used,flex⟩ := involved _ _ _ _ ok law all ids hit
  let pred := fun qs : List Question =>
    (∀ a ∈ qs, inUse rows ids a ∧ saved base g a) ∧ fails rows base q ids qs
  have full : pred (relevant rows (saved base g) ids) :=
    ⟨fun _ m => (mem_relevant ..).mp m,hit⟩
  obtain ⟨qs,⟨good,no⟩,minKeep⟩ := shortest pred _ full
  exact ⟨ids,qs,used,flex,good,no,minRows,fun ps lt a b => minKeep ps lt ⟨a,b⟩⟩
end Revision
end Obligations.Audit.BookFill.Sparse
