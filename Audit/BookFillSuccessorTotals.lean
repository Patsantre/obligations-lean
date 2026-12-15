import Audit.BookFillSuccessorTests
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

variable (tail : (k : X) → V k)
local notation "E" => extendIV p b cut d m tail
local notation "A" => afterReceipt p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash onDay d

theorem successor_conservation (deal : ResaleOK p d m onDay cut) (cap : b ≤ principal p)
    (o : Full (ivFields Id Party V)) (fit : fitsIV p terms xs b d m cut q.reading o) :
    let a := recordedIV o .assignment
    let notice := recordedIV o .advice
    a.holder = notice.notifiedPayee ∧ notice.lastDeal = some m.deal ∧
    a.holderLeft + a.retainedLeft = d.remaining.surety ∧
    a.holderLeft + a.retainedLeft + d.toSurety = existing p + min p.suretyPayment.amount b ∧
    a.holderLeft ≤ m.quantity ∧ a.holderLeft ≤ d.remaining.surety := by
  obtain ⟨eq,_,_,report⟩ := (iv_fit _ _ _ _ _ _ _ _ _ _ deal cap).mp fit
  rw [report]
  unfold exactCredit at eq
  refine ⟨rfl,rfl,?_,?_,Nat.min_le_left _ _,Nat.min_le_right _ _⟩
  all_goals simp only [ledgerIV,assignedValue]; omega

local notation "J" => jointIV p q terms xs b other c a out cut day amount x comparison u f closed hearing pool cash onDay d m tail

theorem successor_claims (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (allowed : BookSanctions.allowed q x) :
    let possible := fun n => ∃ report, J n report
    (∃ n, possible n) ∧
    (∀ v, BookChronology.claims p B cut day xs = .ok v ↔
      ∃ n, v = result (B).file n ∧ ∀ k, possible k ↔ k = n) ∧
    ((∃ issue, BookChronology.claims p B cut day xs = .error issue) ↔
      ∃ n k, possible n ∧ possible k ∧ n ≠ k) := by
  intro poss
  have eq : poss = A E := by
    funext n
    apply propext
    dsimp only [poss]
    simp only [jointIV_exact p q terms xs b other c a out cut day amount x comparison
      u f closed hearing pool cash onDay d m tail ok run before after ord cap link fault same bondOK
      sale initial deal allowed,exists_and_left,exists_eq,and_true]
    exact (receipt_exact p q terms xs b other c a out cut day amount x comparison u f closed
      hearing pool cash onDay d E ok run before after ord cap link fault same bondOK sale allowed n).symm
  rw [eq]
  exact receipt_program p q terms xs b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d E ok run before after ord cap link fault same bondOK sale allowed

end Obligations.Audit.BookFill
