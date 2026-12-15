import Audit.BookCoherenceJoin
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

structure Bounds where
  lower : Nat
  upper : Nat
  concurrent : Nat
  ordered : lower ≤ upper

abbrev History := Assessment Bounds Unit

def vary (b : History) : BookFiling.Case :=
  {c with lower := b.history.lower, upper := b.history.upper, concurrent := b.history.concurrent, bounds := b.history.ordered}

def sourceFacts (s : Slot (refs c)) (h : Bounds) :
    (instanceAt (number (refs c) s) ((plan c).args s)).History := by
  by_cases e : (number (refs c) s).2.val = 11
  · have eq : (instanceAt (number (refs c) s) ((plan c).args s)).History =
        SuretyConsistency.FilingBounds := by
      obtain ⟨k,i,hk⟩ := s
      subst k
      cases i <;> first | rfl | (change (10 : Nat) = 11 at e; cases e)
    exact cast eq.symm ⟨c.payment.afterDebtor,h.lower,h.upper,h.concurrent⟩
  exact (plan c).facts s ()

def moving : Plan (refs c) Bounds Field (fun _ => Nat) where
  args := (plan c).args
  facts := sourceFacts c
  terms := (plan c).terms
  active _ _ := true
  write := (plan c).write

abbrev db := data (refs c) (moving c)

theorem legal (b : History) : validAt (refs c) (moving c) b r := by
  intro i _
  constructor
  · cases i
    · exact c.ordered
    · exact b.history.ordered
    · exact b.history.ordered
  intro x y _ _ eq
  cases i <;> change x = y at eq <;> rw [eq]

def raw (n : Nat) (s : Slot (refs c)) : Option (Answer (refs c) (db c) s) := by
  by_cases e : (number (refs c) s).2.val = 11
  · have eq : Answer (refs c) (db c) s = Nat := by
      obtain ⟨k,i,hk⟩ := s
      subst k
      cases i <;> first | rfl | (change (10 : Nat) = 11 at e; cases e)
    exact some (cast eq.symm n)
  exact none

end Obligations.Audit.BookCoherence.Filings
