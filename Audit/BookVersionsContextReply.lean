import Audit.BookVersionsContext
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

private theorem context_root (q : Paragraph) (h : LocalVariants.fixed (leader q) ≠ true) :
    leader q = q := by
  rcases split_rows q with f | rfl | ⟨k,rfl⟩
  · exact (h f).elim
  · rfl
  cases k <;> rfl


variable (rule other : PolicyByFacts) (s t : Source P r)
local notation "R" => byFacts (P := P) rule

variable (c : Revision s.book) (d : Revision t.book)
local notation "A" => revise s.book c
local notation "B" => revise t.book d

theorem context_reply (hs : reflects s R) (ht : reflects t (byFacts other))
    (xs ys : Lawsuits String P) (q u : Paragraph)
    (ctx : contextOf rule (query A xs q) = contextOf other (query B ys u))
    (e : query A xs q = query B ys u) :
    reply A (answer s R c hs xs) q = reply B (answer t (byFacts other) d ht ys) u := by
  have a := correct s R c hs xs
  have b := correct t (byFacts other) d ht ys
  have eq : leader q = leader u := congrArg Question.q e
  by_cases f : LocalVariants.fixed (leader q) = true
  · rw [a.1.2 _ f,b.1.2 _ (eq ▸ f),e]
  have same := (context_root q f).symm.trans (eq.trans (context_root u (by rwa [← eq])))
  subst u
  rcases split_rows q with fix | rfl | ⟨k,rfl⟩
  · exact (f fix).elim
  · rw [suit_reply _ _ _ a.1.1,suit_reply _ _ _ b.1.1,a.2.1,b.2.1,same_lower _ _ _ _ e]
  apply (triple_eq ..).mpr
  have off := distinct_suit k
  rw [query_stable _ _ _ off,query_stable B _ _ off] at e
  have base := (same_query _ c _ off).trans (e.trans (same_query _ d _ off).symm)
  rw [query_stable _ _ _ off,query_stable B _ _ off,← same_query _ c _ off,← same_query _ d _ off] at ctx
  exact (a.2.2 k).trans ((congrArg some (contextual_pick rule other s t hs ht k ctx base)).trans (b.2.2 k).symm)

end Obligations.Audit.BookFill.Versions
