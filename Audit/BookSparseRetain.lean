import Audit.BookSparsePrior
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

open BookSuretyPayment
namespace Prior
variable (es : I → Episode T) (hold : Request → Bool) (prev : Selection)

def agrees (g : Question → Reply) :=
  ∀ i, hold (ask es i) = true → g (issue (ask es i)) = decisionOf (award prev (ask es i))

theorem necessary (g : Question → Reply) (s : sound g) (o : Ledger Values T)
    (all : runs (plans es) g o) (locked : agrees es hold prev g) : feasible es hold prev := by
  have one (i) := (fit (es i) g s o).mp (all i _ rfl)
  let n := fun i => (one i).choose
  have hit (i) : g (issue (ask es i)) = decisionOf (n i) := (one i).choose_spec.1
  refine ⟨(required_fields es g s o all).1,(intervals_exact ..).mp ⟨n,?_,?_⟩⟩
  · intro i
    exact (bounds ..).mpr ⟨required (es i).suit s (hit i),
      fun h => decision_inj ((hit i).symm.trans (locked i h))⟩
  intro i j e
  rcases e with tag|question
  · have eq (z) : o (.surviving,(es z).tag .surviving) = some (n z) :=
      congrFun (one z).choose_spec.2.2 .surviving
    exact Option.some.inj (by rw [← eq,← eq,tag])
  apply decision_inj
  rw [← hit,← hit,ask,ask,question]

def untouched (q : Question) :=
  ∀ h : q.q = paragraph .suit, outside es hold (unpackSuit q h)

theorem restore (base : Question → Reply)
    (safe : ∀ p, sound (changeLaw p base)) (ok : feasible es hold prev) :
    ∃ p o, runs (plans es) (changeLaw p base) o ∧
      ∀ q, untouched es hold q → changeLaw p base q = changeLaw prev base q := by
  obtain ⟨p,keep,same⟩ := select es hold prev ok
  obtain ⟨o,eq⟩ := common_sheet es (fun i => award p (ask es i)) same ok.1
  refine ⟨p,o,?_,?_⟩
  · intro i b hb
    change b = BookChronology.input (es i).s at hb
    subst b
    exact (fit (es i) _ (safe p) _).mpr ⟨_,changed_issue _ _ _,ok.1.1 i,eq i⟩
  intro q h
  by_cases e : q.q = paragraph .suit
  · simp only [changeLaw,dif_pos e,award,keep _ (h e)]
  simp only [changeLaw,dif_neg e]

theorem retained (base g : Question → Reply)
    (keep : ∀ q, untouched es hold q → g q = changeLaw prev base q) :
    agrees es hold prev g := by
  intro i h
  have off : untouched es hold (issue (ask es i)) := fun _ => .inl h
  exact (keep _ off).trans (changed_issue ..)
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
