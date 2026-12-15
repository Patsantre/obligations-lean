import Audit.BookFillChargesScope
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
variable (s : Supply Id Party (fields Id Party V) afterCharges)
local notation "D" => rest terms (plus p b other c (withCharges p q s))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D

def more : List (Paragraph × Unit) :=
  [(accrual,()),(⟨.security,2⟩,()),(⟨.security,3⟩,()),(relief,()),(interest,())]

theorem twelve_rows (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (o : Full (fields Id Party V)) (h : twelve p q terms xs b other c a out cut day amount o)
    (j : Paragraph × Unit) (m : j ∈ chosen ++ more) :
    LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day xs) q.reading) ∧
    BookColumns.accepts R W (stamp cut day xs) q.reading o j := by
  rcases (ChoiceLossBook.mem_append ..).mp m with old|new
  · obtain ⟨_,_,n,bounds,t,rfl⟩ := (twelve_exact _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK _).mp h
    exact seven_rows p b other c terms xs q.reading (fullRecord p b other c a n t) a n out cut day amount (withCharges p q s)
      ord lastOK bounds rfl ((right p b c _).mpr rfl) j old
  obtain ⟨rt,rr,ri⟩ := charges_ready (V := V) p q terms xs ok
  have aux (k : Paragraph) (missingK : missing k)
      (e : leader k = accrual ∨ leader k = relief ∨ leader k = interest) :
      LocalVariants.validUse (row R (BookColumns.book R W) (k,())) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o (k,()) := by
    rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ missingK,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ missingK]
    have atRoot (l : Paragraph) (hl : missing l) (e : l = accrual ∨ l = relief ∨ l = interest) :
        let v := plus p b other c (withCharges p q s) l hl
        ready v terms xs q.reading ∧ fits v terms xs q.reading o := by
      have jump (h₁ : l ≠ refusalRoot) (h₂ : l ≠ dateRoot) :
          plus p b other c (withCharges p q s) l hl =
          withCharges p q s l ⟨⟨hl,h₁⟩,h₂⟩ := by simp [plus,add,h₁,h₂]
      have h₁ : l ≠ refusalRoot := by rcases e with rfl|rfl|rfl <;> intro bad <;> cases bad
      have h₂ : l ≠ dateRoot := by rcases e with rfl|rfl|rfl <;> intro bad <;> cases bad
      dsimp only
      rw [jump h₁ h₂]
      rcases e with rfl|rfl|rfl
      · simpa [withCharges,add] using And.intro rt h.2.1
      · have ne := wantReview.2
        simpa [withCharges,add,ne] using And.intro rr h.2.2.1
      · have ne := wantInterest.2
        have ne' := wantInterest.1.2
        simpa [withCharges,add,ne,ne'] using And.intro ri h.2.2.2
    exact atRoot _ _ e
  simp only [more,List.mem_cons,List.not_mem_nil,or_false] at new
  rcases new with rfl|rfl|rfl|rfl|rfl
  · exact aux accrual rfl (.inl rfl)
  · exact aux ⟨.security,2⟩ rfl (.inl rfl)
  · exact aux ⟨.security,3⟩ rfl (.inl rfl)
  · exact aux relief rfl (.inr (.inl rfl))
  · exact aux interest rfl (.inr (.inr rfl))

end Obligations.Audit.BookFill
