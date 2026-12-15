import Audit.BookFillSuccessorScope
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
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale Id Party)
variable (s : Supply Id Party (ivFields Id Party V) afterIV)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m s))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


def twentySevenRows : List (Paragraph × Unit) :=
  [(financeRoot,()),(resaleRoot,()),(⟨.succession,1⟩,()),(⟨.succession,2⟩,()),
    (letterRoot,()),(defenceRoot,())] ++ twentyOneRows

theorem twentySeven_rows (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p B b)
    (act : actorOK q u) (fault : faultOK q f closed) (deal : ResaleOK p d m onDay cut)
    (o : Full (ivFields Id Party V))
    (h : twelve p q terms xs b other c a B cut day amount o)
    (line : fits (offsetItem q x comparison (actorKind Id Party (saleKind (successorValue Id Party V)))) terms xs q.reading o)
    (attr : attribution q terms xs u f closed o)
    (bond : fits (bondItem p hearing (successorValue Id Party V)) terms xs q.reading o)
    (sale : fits (saleItem p B pool cash (successorValue Id Party V)) terms xs q.reading o)
    (iv : fitsIV p terms xs b d m cut q.reading o)
    (j : Paragraph × Unit) (mem : j ∈ twentySevenRows) :
    LocalVariants.validUse (row R (BookColumns.book R W) j) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o j := by
  obtain ⟨v,w,y,z⟩ := iv_ready (V := V) p terms xs b d m onDay cut q.reading deal
  have aux (n : Paragraph) (miss : missing n)
      (e : leader n = financeRoot ∨ leader n = resaleRoot ∨ leader n = letterRoot ∨ leader n = defenceRoot) :
      LocalVariants.validUse (row R (BookColumns.book R W) (n,())) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o (n,()) := by
    rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ miss,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ miss]
    have atRoot (l : Paragraph) (hl : missing l)
        (e : l = financeRoot ∨ l = resaleRoot ∨ l = letterRoot ∨ l = defenceRoot) :
        let item := plus p b other c (withCharges p q (withOffset q x comparison
          (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m s))))) l hl
        ready item terms xs q.reading ∧ fits item terms xs q.reading o := by
      have need : afterSale l := by
        rcases e with rfl|rfl|rfl|rfl
        · exact wantFinance
        · exact wantResale.1
        · exact wantLetter.1.1
        exact wantDefence.1.1.1
      have earlier := need.1.1
      have prior := earlier.1.1.1
      dsimp only
      simp only [plus,withCharges,withOffset,withActor,withBond,add,dif_neg need.2,dif_neg need.1.2,
        dif_neg earlier.2,dif_neg earlier.1.2,dif_neg earlier.1.1.2,dif_neg prior.2,dif_neg prior.1.2,
        dif_neg prior.1.1.2,dif_neg prior.1.1.1.2,dif_neg prior.1.1.1.1.2]
      rcases e with rfl|rfl|rfl|rfl
      · simpa [withIV,add] using And.intro v iv.1
      · simpa [withIV,add,wantResale.2] using And.intro w iv.2.1
      · simpa [withIV,add,wantLetter.2,wantLetter.1.2] using And.intro y iv.2.2.1
      simpa [withIV,add,wantDefence.2,wantDefence.1.2,wantDefence.1.1.2] using And.intro z iv.2.2.2
    exact atRoot _ _ e
  simp only [twentySevenRows,List.cons_append,List.nil_append,List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|old
  · exact aux financeRoot rfl (.inl rfl)
  · exact aux resaleRoot rfl (.inr (.inl rfl))
  · exact aux ⟨.succession,1⟩ rfl (.inr (.inl rfl))
  · exact aux ⟨.succession,2⟩ rfl (.inr (.inl rfl))
  · exact aux letterRoot rfl (.inr (.inr (.inl rfl)))
  · exact aux defenceRoot rfl (.inr (.inr (.inr rfl)))
  exact twentyOne_rows p q terms xs b other c a B cut day amount x comparison u f closed
    hearing pool cash (withIV p b cut d m s) ok ord lastOK act fault o h line attr bond sale j old

end Obligations.Audit.BookFill
