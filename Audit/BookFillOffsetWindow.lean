import Audit.BookFillOffsetJoint
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (s : Supply Id Party (fields Id Party (resultKind V)) afterOffset)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison s)))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


def thirteenRows := (offsetRoot,()) :: (chosen ++ more)

theorem thirteen_test (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (same : aligned p q b) (allowed : BookSanctions.allowed q x) (tail : (k : X) → V k)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option X)))) :
    passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day xs,thirteenRows,keys⟩ := by
  let t := summaryOf out cut day xs
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok out cut day xs).2).1
  obtain ⟨z,w⟩ := (BookSanctions.extend q ok x).mpr allowed
  obtain ⟨v,h,line⟩ := (thirteen_exact p q terms xs b other c a out cut day amount x comparison tail
    (lo amount t) ok ord lastOK z).mpr ⟨same,bounds,w⟩
  let o := fullRecord p b other c a (lo amount t) (extras q x v (output z tail))
  have rows (j : Paragraph × Unit) (m : j ∈ thirteenRows) :
      LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o j := by
    rcases List.mem_cons.mp m with rfl|old
    · have miss : missing offsetRoot := rfl
      rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ miss,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ miss]
      have eq : leader offsetRoot = offsetRoot := rfl
      have ne := wantOffset.2
      have ne' := wantOffset.1.2
      have ne'' := wantOffset.1.1.2
      have a₁ := wantOffset.1.1.1.2
      have a₂ := wantOffset.1.1.1.1.2
      simpa [eq,plus,withCharges,withOffset,add,ne,ne',ne'',a₁,a₂,dif_neg,dif_pos,
        eq_self_iff_true] using And.intro (offset_ready (V := V) q terms xs x comparison ok) line
    exact twelve_rows p q terms xs b other c a out cut day amount (withOffset q x comparison s)
      ok ord lastOK o h j old
  exact BookColumns.subset R W _ _ _ _ (fun i m => (rows i m).1) (fun i m => (rows i m).2) keys

end Obligations.Audit.BookFill
