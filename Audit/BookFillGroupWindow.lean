import Audit.BookFillTitleScope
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


theorem ignoreAdded {need : Paragraph → Prop} {k l : Paragraph} (i : Item Id Party V k)
    (tail : Supply Id Party V (exceptFor need k)) (h : need l) (ne : l ≠ k) :
    add k i tail l h = tail l ⟨h,ne⟩ := by
  unfold add
  rw [dif_neg ne]

theorem later_row (o : Full (ivFields Id Party V)) (n : Paragraph)
    (miss : missing n) (need : afterIV (leader n))
    (ok : ready (s (leader n) need) terms xs q.reading)
    (fit : fits (s (leader n) need) terms xs q.reading o) :
    LocalVariants.validUse (row R (BookColumns.book R W) (n,())) (assess (stamp cut day xs) q.reading) ∧
      BookColumns.accepts R W (stamp cut day xs) q.reading o (n,()) := by
  rw [valid_row _ _ _ _ _ _ _ _ _ _ _ _ _ miss,fit_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ miss]
  have shift (l : Paragraph) (hl : missing l) (need : afterIV l) :
      plus p b other c (withCharges p q (withOffset q x comparison
        (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m s))))) l hl = s l need := by
    unfold plus withCharges withOffset withActor withBond withIV
    rw [ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.1.2,
      ignoreAdded _ _ _ need.1.1.2,
      ignoreAdded _ _ _ need.1.2,
      ignoreAdded _ _ _ need.2]
  rw [shift _ _ need]
  exact ⟨ok,fit⟩

end Obligations.Audit.BookFill
