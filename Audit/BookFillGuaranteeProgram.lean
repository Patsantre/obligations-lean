import Audit.BookFillBlockProgram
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


def guaranteeRows : List (Paragraph × Unit) :=
  [(⟨.security,12⟩,()),
   (⟨.security,13⟩,()),
   (⟨.security,14⟩,()),
   (⟨.security,15⟩,()),
   (⟨.security,16⟩,()),
   (⟨.security,17⟩,()),
   (⟨.security,18⟩,()),
   (⟨.security,20⟩,()),
   (⟨.security,22⟩,()),
   (⟨.security,23⟩,())]

theorem guarantee_cover (j : Paragraph × Unit) (h : j ∈ guaranteeRows) :
    missing j.1 ∧ ∃ i, leader j.1 = gRoot i := by
  simp [guaranteeRows] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,.call,rfl⟩
  · exact ⟨rfl,.call,rfl⟩
  · exact ⟨rfl,.revision,rfl⟩
  · exact ⟨rfl,.assign,rfl⟩
  · exact ⟨rfl,.release,rfl⟩
  · exact ⟨rfl,.packet,rfl⟩
  · exact ⟨rfl,.packet,rfl⟩
  · exact ⟨rfl,.hold,rfl⟩
  · exact ⟨rfl,.ending,rfl⟩
  · exact ⟨rfl,.cover,rfl⟩

theorem fortyFour_program (tail : (k : X) → V k) (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (matchDoc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (available : bankOK L gap = true)
    (keys : List (Columns (BookBankGap.Field ⊕ (GKey ⊕ X)))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,guaranteeRows ++ thirtyFourRows,keys⟩ := by
  obtain ⟨legal,tr,_,computed⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  exact block_program p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap G H s tail ok run before after ord cap link
    fault same bondOK sale act initial deal valid matchDoc allowed ((bankOK_exact _ _ _).mp available)
    (gValues l tr) legal computed guaranteeRows guarantee_cover keys

end Obligations.Audit.BookFill
