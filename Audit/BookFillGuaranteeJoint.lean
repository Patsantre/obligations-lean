import Audit.BookFillGuaranteeScope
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
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
variable (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (gap : Option Int)
local notation "G" => guarantee Party
local notation "H" => guaranteeSource l candidate ex pause
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (s : Supply Id Party (Block.fields (guarantee Party) Id Party V) (Block.remaining (guarantee Party)))
local notation "T" => Block.add G H s
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


variable (tail : (k : X) → V k)
variable (report : (k : TitleKey) → TitleValue Id Party k)
variable (y : BookBankGap.Field → Int)
variable (answers : Block.values (guarantee Party))
local notation "E" => extendIV p b cut d m (reportTail (bankTail y (Block.append G answers tail)) report)

def joint44 (n : Nat) :=
  ∃ z v, let o := fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E))))
         ((((twelve p q terms xs b other c a B cut day amount o ∧
           fits (offsetItem q x comparison (actorKind Id Party (saleKind (successorValue Id Party
             (titleType Id Party (bankType (Block.extend G V))))))) terms xs q.reading o) ∧ attribution q terms xs u f closed o) ∧
           fits (bondItem p hearing (successorValue Id Party (titleType Id Party (bankType (Block.extend G V))))) terms xs q.reading o ∧
           fits (saleItem p B pool cash (successorValue Id Party (titleType Id Party (bankType (Block.extend G V))))) terms xs q.reading o) ∧
         fitsIV p terms xs b d m cut q.reading o ∧ recordedIV o = ledgerIV p b d m cut) ∧
         (∀ k, fits (titleItem p d m onDay cut g acct (V := bankType (Block.extend G V)) k) terms xs q.reading o) ∧
         (∀ i, fits (bankItem L gap (Block.extend G V) i) terms xs q.reading o) ∧
         ∀ i, fits (Block.item G H V i) terms xs q.reading o

theorem joint44_exact (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (allowed : BookSanctions.allowed q x) (n : Nat) :
    joint44 p q terms xs b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct l candidate award ex pause loss proved limitLoss proof gap tail report y answers n ↔
      (lo amount (summaryOf B cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf B cut day xs)) ∧
      (sameDocument p d m cut g ∧ report = titleLedger p d m onDay cut g acct) ∧
        BookBankGap.possible L gap q.reading y ∧ Block.solved terms q.reading G H answers := by
  have original := joint34_exact p q terms xs b other c a out cut day amount x comparison
    u f closed hearing pool cash onDay d m g acct L gap (Block.append G answers tail) report y
    ok run before after ord cap link fault same bondOK sale initial deal valid allowed n
  have read (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party) :=
    Block.fit terms xs q.reading G H
      (fullRecord p b other c a n (extras q x v (output z (episodeTail q (saleTail (some d) E)))))
  constructor
  · rintro ⟨z,v,prior,title,bankFit,extra⟩
    obtain ⟨bounds,doc,bankOK⟩ := original.mp ⟨z,v,prior,title,bankFit⟩
    exact ⟨bounds,doc,bankOK,(read z v).mp extra⟩
  rintro ⟨bounds,doc,bankOK,extra⟩
  obtain ⟨z,v,prior,title,bankFit⟩ := original.mpr ⟨bounds,doc,bankOK⟩
  exact ⟨z,v,prior,title,bankFit,(read z v).mpr extra⟩

end Obligations.Audit.BookFill
