import Audit.BookFillActorScope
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
variable (u : PerformerConsistency.History Id Party) (f : Moment → Responsibility.Facts Id)
  (closed : Option Moment)
variable (s : Supply Id Party (accountFields Id Party V) afterActor)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed s))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


def sixteenRows : List (Paragraph × Unit) :=
  [(faultRoot,()),(actorRoot,()),(⟨.liability,11⟩,())] ++ thirteenRows

theorem sixteen_rows (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed)
    (o : Full (accountFields Id Party V))
    (h : twelve p q terms xs b other c a out cut day amount o)
    (line : fits (offsetItem q x comparison (actorKind Id Party V)) terms xs q.reading o)
    (attr : attribution q terms xs u f closed o)
    (j : Paragraph × Unit) (m : j ∈ sixteenRows) :
    LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o j := by
  obtain ⟨ar,fr⟩ := prepared (V := V) q terms xs u f closed act fault
  have aux (n : Paragraph) (miss : missing n)
      (e : leader n = faultRoot ∨ leader n = actorRoot ∨ leader n = offsetRoot) :
      LocalVariants.validUse (row R (BookColumns.book R W) (n,())) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o (n,()) := by
    rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ miss,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ miss]
    have atRoot (l : Paragraph) (hl : missing l)
        (e : l = faultRoot ∨ l = actorRoot ∨ l = offsetRoot) :
        let v := plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed s))) l hl
        ready v terms xs q.reading ∧ fits v terms xs q.reading o := by
      have need : afterCharges l := by
        rcases e with rfl|rfl|rfl
        · exact wantFault.1
        · exact wantActor.1.1
        exact wantOffset
      dsimp only
      simp only [plus,withCharges,add,dif_neg need.2,dif_neg need.1.2,dif_neg need.1.1.2,
        dif_neg need.1.1.1.2,dif_neg need.1.1.1.1.2]
      rcases e with rfl|rfl|rfl
      · simpa [withOffset,withActor,add,wantFault.2] using And.intro fr attr.1
      · simpa [withOffset,withActor,add,wantActor.2,wantActor.1.2] using And.intro ar attr.2
      simpa [withOffset,add] using And.intro (offset_ready (V := actorKind Id Party V) q terms xs x comparison ok) line
    exact atRoot _ _ e
  simp only [sixteenRows,thirteenRows,List.cons_append,List.nil_append,List.mem_cons] at m
  rcases m with rfl|rfl|rfl|rfl|old
  · exact aux faultRoot rfl (.inl rfl)
  · exact aux actorRoot rfl (.inr (.inl rfl))
  · exact aux ⟨.liability,11⟩ rfl (.inr (.inl rfl))
  · exact aux offsetRoot rfl (.inr (.inr rfl))
  exact twelve_rows p q terms xs b other c a out cut day amount
    (withOffset q x comparison (withActor q u f closed s)) ok ord lastOK o h j old

end Obligations.Audit.BookFill
