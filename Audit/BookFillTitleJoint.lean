import Audit.BookFillTitleProgram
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
variable (g : DealFacts Id Party) (acct : Collection Id Party d)
variable (s : Supply Id Party (titleFields Id Party V) afterTitle)
local notation "S" => withTitle p d m onDay cut g acct s
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D

variable (tail : (k : X) → V k)
variable (report : (k : TitleKey) → TitleValue Id Party k)
def reportTail : (j : TitleKey ⊕ X) → titleType Id Party V j
  | .inl k => report k
  | .inr i => tail i
local notation "E" => extendIV p b cut d m (reportTail tail report)

def joint32 (n : Nat) :=
  ∃ z v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E))))
         ((((twelve p q terms xs b other c a B cut day amount o ∧
           fits (offsetItem q x comparison (actorKind Id Party (saleKind (successorValue Id Party
             (titleType Id Party V))))) terms xs q.reading o) ∧ attribution q terms xs u f closed o) ∧
           fits (bondItem p hearing (successorValue Id Party (titleType Id Party V))) terms xs q.reading o ∧
           fits (saleItem p B pool cash (successorValue Id Party (titleType Id Party V))) terms xs q.reading o) ∧
         fitsIV p terms xs b d m cut q.reading o ∧ recordedIV o = ledgerIV p b d m cut) ∧
         ∀ k, fits (titleItem p d m onDay cut g acct (V := V) k) terms xs q.reading o

theorem joint32_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (allowed : BookSanctions.allowed q x) (n : Nat) :
    joint32 p q terms xs b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct tail report n ↔
      (lo amount (summaryOf B cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf B cut day xs)) ∧
      sameDocument p d m cut g ∧ report = titleLedger p d m onDay cut g acct := by
  have original := (jointIV_exact p q terms xs b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d m (reportTail tail report) ok run before after ord cap link
    fault same bondOK sale initial deal allowed n (ledgerIV p b d m cut)).trans (and_iff_left rfl)
  have read (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) :=
    title_group_fit p terms xs d m onDay cut q.reading g acct
      (fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E))))) deal valid rfl
  constructor
  · rintro ⟨z,v,prior,rest⟩
    exact ⟨original.mp ⟨z,v,prior⟩,(read z v).mp rest⟩
  rintro ⟨bounds,doc,eq⟩
  obtain ⟨z,v,h⟩ := original.mpr bounds
  exact ⟨z,v,h,(read z v).mpr ⟨doc,eq⟩⟩

theorem turnover_conservation (run : p.post = .ok out)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (initial : balancedBefore p) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (valid : TitleOK p d m cut g acct) :
    acct.holderBalance + acct.retained + acct.discharged + d.toSurety =
      existing p + min p.suretyPayment.amount b ∧
    (∃ totals, turnoverValue p d m cut g acct = .ok totals) := by
  have eq := credit_exact p q terms b a out cut day amount pool cash onDay d run before after initial sale
  unfold exactCredit at eq
  have bound := acct.withinRemaining
  have balanced := acct.balanced
  constructor
  · unfold ClaimTransfer.Account.holderBalance
    omega
  exact ⟨_,AssignmentTurnoverConsistency.turnover_result _ _ (title_valid p d m onDay cut g acct valid).2⟩

end Obligations.Audit.BookFill
