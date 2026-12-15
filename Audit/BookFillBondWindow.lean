import Audit.BookFillBondScope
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
variable (hearing : Surety.Hearing Id Party) (pool : Surety.Balances) (cash : Nat)
variable (s : Supply Id Party (saleFields Id Party V) afterSale)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing out pool cash s)))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D


def twentyOneRows : List (Paragraph × Unit) :=
  [(bondRoot,()),(⟨.security,6⟩,()),(⟨.security,7⟩,()),(⟨.security,8⟩,()),(saleRoot,())] ++ sixteenRows

theorem twentyOne_rows (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (act : actorOK q u) (fault : faultOK q f closed)
    (o : Full (saleFields Id Party V))
    (h : twelve p q terms xs b other c a out cut day amount o)
    (line : fits (offsetItem q x comparison (actorKind Id Party (saleKind V))) terms xs q.reading o)
    (attr : attribution q terms xs u f closed o)
    (bond : fits (bondItem p hearing V) terms xs q.reading o)
    (sale : fits (saleItem p out pool cash V) terms xs q.reading o)
    (j : Paragraph × Unit) (m : j ∈ twentyOneRows) :
    LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o j := by
  obtain ⟨br,sr⟩ := bond_ready (V := V) p terms xs hearing out pool cash q.reading
  have aux (n : Paragraph) (miss : missing n) (e : leader n = bondRoot ∨ leader n = saleRoot) :
      LocalVariants.validUse (row R (BookColumns.book R W) (n,())) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o (n,()) := by
    rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ miss,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ miss]
    have atRoot (l : Paragraph) (hl : missing l) (e : l = bondRoot ∨ l = saleRoot) :
        let v := plus p b other c (withCharges p q (withOffset q x comparison
          (withActor q u f closed (withBond p hearing out pool cash s)))) l hl
        ready v terms xs q.reading ∧ fits v terms xs q.reading o := by
      have need : afterActor l := by
        rcases e with rfl|rfl
        · exact wantBond
        exact wantSale.1
      have prior := need.1.1.1
      dsimp only
      simp only [plus,withCharges,withOffset,withActor,add,dif_neg need.2,dif_neg need.1.2,
        dif_neg need.1.1.2,dif_neg prior.2,dif_neg prior.1.2,dif_neg prior.1.1.2,
        dif_neg prior.1.1.1.2,dif_neg prior.1.1.1.1.2]
      rcases e with rfl|rfl
      · simpa [withBond,add] using And.intro br bond
      simpa [withBond,add,wantSale.2] using And.intro sr sale
    exact atRoot _ _ e
  simp only [twentyOneRows,List.cons_append,List.nil_append,List.mem_cons] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|old
  · exact aux bondRoot rfl (.inl rfl)
  · exact aux ⟨.security,6⟩ rfl (.inl rfl)
  · exact aux ⟨.security,7⟩ rfl (.inl rfl)
  · exact aux ⟨.security,8⟩ rfl (.inl rfl)
  · exact aux saleRoot rfl (.inr rfl)
  exact sixteen_rows p q terms xs b other c a out cut day amount x comparison u f closed
    (withBond p hearing out pool cash s) ok ord lastOK act fault o h line attr j old

end Obligations.Audit.BookFill
