import Audit.BookFillPriceBalance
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
variable (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
local notation "G" => securityBlock Party
local notation "H" => combineSource (guarantee Party) (priceBlock Party) (distinctPrice Party)
  (guaranteeSource l candidate ex pause) (priceSource price side damage)
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (s : Supply Id Party (Block.fields (securityBlock Party) Id Party V) (Block.remaining (securityBlock Party)))
local notation "T" => Block.add G H s
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


def priceRows : List (Paragraph × Unit) :=
  [(⟨.security,0⟩,()),(⟨.security,24⟩,()),(⟨.security,25⟩,()),(⟨.security,26⟩,()),(⟨.security,27⟩,())]

theorem security_cover (P : Type) [DecidableEq P]
    (j : Paragraph × Unit) (h : j ∈ priceRows ++ guaranteeRows) :
    missing j.1 ∧ ∃ i, leader j.1 = (securityBlock P).root i := by
  rcases (ChoiceLossBook.mem_append ..).mp h with priceRow|otherRow
  · simp [priceRows] at priceRow
    rcases priceRow with rfl|rfl|rfl|rfl|rfl
    · exact ⟨rfl,.inr .backing,rfl⟩
    · exact ⟨rfl,.inr .earnest,rfl⟩
    · exact ⟨rfl,.inr .earnest,rfl⟩
    · exact ⟨rfl,.inr .fund,rfl⟩
    exact ⟨rfl,.inr .fund,rfl⟩
  obtain ⟨miss,i,eq⟩ := guarantee_cover j otherRow
  exact ⟨miss,.inl i,eq⟩

def fortyNineRows := (priceRows ++ guaranteeRows) ++ thirtyFourRows

theorem fortyNine_program (tail : (k : X) → V k) (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (matchDoc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (available : bankOK L gap = true) (connectedPrice : linkedPrice l price)
    (keys : List (Columns (BookBankGap.Field ⊕ ((GKey ⊕ PriceKey) ⊕ X)))) :
    ∀ files : Lawsuits Id Party,
      passesTest R (BookColumns.plan R W) q.reading ⟨stamp cut day files,fortyNineRows,keys⟩ := by
  obtain ⟨a1,tr,_,h1⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  obtain ⟨base,h2,_⟩ := price_reading l price side damage terms q.reading connectedPrice
  have a2 := price_valid l price side damage terms q.reading connectedPrice
  have legal : Block.valid terms q.reading G H := (combined_valid ..).mpr ⟨a1,a2⟩
  let values := combineValues (guarantee Party) (priceBlock Party) (distinctPrice Party)
    (gValues l tr) (priceAnswers price side damage base)
  have computed : Block.solved terms q.reading G H values := (combined_solved ..).mpr ⟨h1,h2⟩
  exact block_program p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap G H s tail ok run before after ord cap link
    fault same bondOK sale act initial deal valid matchDoc allowed ((bankOK_exact _ _ _).mp available)
    values legal computed _ (security_cover Party) keys

end Obligations.Audit.BookFill
