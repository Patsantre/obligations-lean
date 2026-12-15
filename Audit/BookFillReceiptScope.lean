import Audit.BookFillReceiptDates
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
variable (s : Supply Id Party (saleFields Id Party V) afterSale)
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash s)))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem receipt_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (act : actorOK q u) (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d) :
    (∀ t, histories cut day t → ∀ js ks,
      completeTest (location p cut day D) (BookColumns.plan R W) q.reading t js ks) ↔
    ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        allFit terms files q.reading s (fullRecord p b other c a n (extras q x v
          (output z (episodeTail q (saleTail (some d) tail))))) := by
  obtain ⟨poolOK,_,_,e⟩ := realized_balances p q terms out cut day amount pool cash onDay d run link sale
  have good : matchesLast p B b := last p out a b run before after
  have base := linked p q b a out run before after cap link
  rw [twentyOne_all p q terms b other c a B cut day amount x comparison u f closed hearing
    pool cash s ok ord good act fault,and_iff_right base,and_iff_right same,and_iff_right bondOK,
    and_iff_right poolOK,e]

variable (tail : (k : X) → V k)

theorem receipt_rows (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (allowed : BookSanctions.allowed q x) (act : actorOK q u)
    (keys : List (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option (Option (Option (Option X)))))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,twentyOneRows,keys⟩ := by
  intro files
  let t := summaryOf B cut day files
  have bounds := (range cut day amount t _).mp (endpoints cut day amount t (summary_ok B cut day files).2).1
  have poolOK := (realized_balances p q terms out cut day amount pool cash onDay d run link sale).1
  exact twentyOne_test p q terms files b other c a B cut day amount x comparison u f closed hearing
    pool cash s tail (lo amount t) ok ord (last p out a b run before after) act fault same
    (linked p q b a out run before after cap link) allowed bounds bondOK poolOK keys

end Obligations.Audit.BookFill
