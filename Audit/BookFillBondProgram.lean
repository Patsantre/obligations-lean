import Audit.BookFillBondJoint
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

variable (tail : (k : X) → V k)

theorem twentyOne_program (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (act : actorOK q u) (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (poolOK : bookBalance p out = .ok pool)
    (allowed : BookSanctions.allowed q x)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option (Option X)))))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,twentyOneRows,keys⟩ := by
  intro files
  let t := summaryOf out cut day files
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok out cut day files).2).1
  exact twentyOne_test p q terms files b other c a out cut day amount x comparison u f closed hearing
    pool cash s tail (lo amount t) ok ord (last p out a b run before after) act fault same
    (linked p q b a out run before after cap link) allowed bounds bondOK poolOK keys

theorem bond_projection (ok : BookSanctions.valid q) (ord : b ≤ a) (lastOK : matchesLast p out b)
    (fault : faultOK q f closed) (n : Nat) (y : Option Surety.Distribution) :
    (∃ z, twentyOne p q terms xs b other c a out cut day amount x comparison u f closed
      hearing pool cash tail n y z) ↔
      heard p hearing = .ok b ∧ bookBalance p out = .ok pool ∧ y = payout terms pool cash q.reading ∧
      connected q u f closed ∧ ∃ v, twelve p q terms xs b other c a out cut day amount
        (fullRecord p b other c a n (extras q x v tail)) := by
  rw [all_choices _ _ _ _ _ _ _ _ _ _ _ _ ok ord lastOK]
  simp only [twentyOne_exact p q terms xs b other c a out cut day amount x comparison u f closed
    hearing pool cash tail n y ok ord lastOK fault,accepted,exists_and_left,BookSanctions.extend q ok x]

end Obligations.Audit.BookFill
