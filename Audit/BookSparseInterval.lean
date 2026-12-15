import Audit.BookSparsePayments
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

variable (es : I → Episode T)
def plans := fragment ∘ es

def balances :=
  (∀ i, (es i).s.last = some (total (es i)).creditedFromSurety) ∧
  ∀ i j k, k ≠ Field.surviving → (es i).tag k = (es j).tag k →
    BookChronology.sheet (total (es i)) 0 k = BookChronology.sheet (total (es j)) 0 k

def edge (i j : I) := (es i).tag .surviving = (es j).tag .surviving ∨
    (es i).s.filing = (es j).s.filing

def low (i : I) := minimum (es i).s.filing
def high (i : I) := maximum (es i).s.filing

def criterion := balances es ∧ overlaps (edge es) (low es) (high es)

theorem stable_field (x : PaymentSplit) (n : Nat) (k : Field) (h : k ≠ .surviving) :
    BookChronology.sheet x n k = BookChronology.sheet x 0 k := by
  cases k <;> first | rfl | contradiction

theorem required_fields (g : Question → Reply) (h : sound g)
    (o : Ledger Values T) (all : runs (plans es) g o) : criterion es := by
  have one (i) := (fit (es i) g h o).mp (all i _ rfl)
  let n := fun i => (one i).choose
  have result (i) : g (issue (es i).s.filing) = decisionOf (n i) :=
    (one i).choose_spec.1
  have eq (i) : atTag o (es i).tag = BookChronology.sheet (total (es i)) (n i) :=
    (one i).choose_spec.2.2
  have same (i j k) (t : (es i).tag k = (es j).tag k) :
      BookChronology.sheet (total (es i)) (n i) k = BookChronology.sheet (total (es j)) (n j) k := by
    rw [← eq,← eq,atTag,atTag,t]
  refine ⟨⟨fun i => (one i).choose_spec.2.1,?_⟩,(intervals_exact ..).mp ⟨n,?_,?_⟩⟩
  · intro i j k off t
    simpa only [stable_field _ _ k off] using same i j k t
  · exact fun i => required (es i).suit h (result i)
  intro i j e
  rcases e with byField|byQuery
  · exact Option.some.inj (same i j .surviving byField)
  apply decision_inj
  rw [← result,← result,byQuery]

theorem common_sheet (n : I → Nat) (agree : ∀ i j, edge es i j → n i = n j)
    (ok : balances es) :
    ∃ o : Ledger Values T, ∀ i, atTag o (es i).tag = BookChronology.sheet (total (es i)) (n i) := by
  let value := fun i => BookChronology.sheet (total (es i)) (n i)
  have same (i j k) (t : (es i).tag k = (es j).tag k) : value i k = value j k := by
    by_cases close : k = .surviving
    · subst k
      exact congrArg some (agree i j (.inl t))
    simp only [value,stable_field _ _ _ close]
    exact ok.2 i j k close t
  letI := Classical.propDecidable
  let present (z : Field × T) := ∃ i, (es i).tag z.1 = z.2
  let o : Ledger Values T := fun z => if h : present z then value h.choose z.1 else none
  refine ⟨o,fun i => ?_⟩
  funext k
  have found : present (k,(es i).tag k) := ⟨i,rfl⟩
  exact (dif_pos found).trans (same _ i k found.choose_spec)
end Payments
end Obligations.Audit.BookFill.Sparse
