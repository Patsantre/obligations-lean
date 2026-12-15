import Audit.BookColumnsTest
import Audit.BookFillSeven
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
open PaymentAllocation
open PartialPerformanceConsistency (partialOffer Outcome)
open DatedPaymentConsistency (datedPayment)
variable (p : ConsecutivePayments Id Party) (b other : Nat) (c : BookPayments.Contract)
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
  (o : Full (kind V)) (a n : Nat)
variable [DecidableEq Id] [DecidableEq Party] (out : PostedPayments Id Party)
  (cut : Moment) (day amount : Nat) (s : Supply Id Party (kind V) remaining)
local notation "D" => rest terms (plus p b other c s)
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

def chosen : List (Paragraph × Unit) :=
  [(paragraph .allocate,()),(paragraph .perform,()),(paragraph .repeatCash,()),(paragraph .suit,()),
   (refusalRoot,()),(⟨.performance,4⟩,()),(dateRoot,())]

theorem seven_rows (ord : b ≤ a) (ok : matchesLast p out b)
    (bounds : lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs))
    (eq : read o = record p a b other n)
    (w : Witness partialOffer (offer p b c) (o (.inr none))) (i : Paragraph × Unit) (m : i ∈ chosen) :
    LocalVariants.validUse (row R (BookColumns.book R W) i) (assess (stamp cut day xs) r) ∧
      BookColumns.accepts R W (stamp cut day xs) r o i := by
  have main (j : Tag) :
      LocalVariants.validUse (row R (BookColumns.book R W) (paragraph j,())) (assess (stamp cut day xs) r) ∧
      BookColumns.accepts R W (stamp cut day xs) r o (paragraph j,()) := by
    refine ⟨valid_included p out a b other cut day amount D xs r ord j,
      (included p out a b other cut day amount D xs r o j).mpr ?_⟩
    have pay := (exact_result p out a b other cut day amount xs r ord (read o)).mpr
      ⟨ok,n,(range ..).mpr bounds,eq⟩
    unfold BookSuretyPayment.possible registry at pay
    rw [RegistryIdentity.exact,BookColumns.joint] at pay
    exact pay j
  have extra (q : Paragraph) (h : missing q) (e : leader q = refusalRoot ∨ leader q = dateRoot) :
      LocalVariants.validUse (row R (BookColumns.book R W) (q,())) (assess (stamp cut day xs) r) ∧
      BookColumns.accepts R W (stamp cut day xs) r o (q,()) := by
    rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ h,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ h]
    have readyNow := both_ready (V := V) p b other c terms xs r
    have one : fits (refusal p b c V) terms xs r o :=
      (refusal_iff ..).mpr ⟨congrFun eq .credit,w⟩
    have two := timing_fits p b other c terms xs r o a n eq
    have aux (k : Paragraph) (hk : missing k) (t : k = refusalRoot ∨ k = dateRoot) :
        ready (plus p b other c s k hk) terms xs r ∧ fits (plus p b other c s k hk) terms xs r o := by
      rcases t with rfl|rfl
      · simpa [plus,add] using And.intro readyNow.1 one
      · have ne : dateRoot ≠ refusalRoot := by intro bad; cases bad
        simpa [plus,add,ne] using And.intro readyNow.2 two
    exact aux _ _ e
  simp only [chosen,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact main .allocate
  · exact main .perform
  · exact main .repeatCash
  · exact main .suit
  · exact extra refusalRoot rfl (.inl rfl)
  · exact extra ⟨.performance,4⟩ rfl (.inl rfl)
  · exact extra dateRoot rfl (.inr rfl)

end Obligations.Audit.BookFill
