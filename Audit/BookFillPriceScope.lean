import Audit.BookFillPriceProgram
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


theorem fortyNine_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (connectedPrice : linkedPrice l price) :
    ∃ answers : Block.values G, Block.solved terms q.reading G H answers ∧
      balancedPrice l price (fun i => answers (.inr i)) ∧ answers (.inl .assign) ≠ .ok .transferred ∧
    (completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct L gap T ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits Id Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims Id Party)
        (y : BookBankGap.Field → Int) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model Id Party) q.interest v ∧
        BookBankGap.possible L gap q.reading y ∧
        allFit terms files q.reading s
          (compose32 p q b other c a cut x onDay d m g acct n z v (bankTail y (Block.append G answers tail)))) := by
  obtain ⟨a1,tr,blocked,h1⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  obtain ⟨base,h2,_⟩ := price_reading l price side damage terms q.reading connectedPrice
  have a2 := price_valid l price side damage terms q.reading connectedPrice
  have legal : Block.valid terms q.reading G H := (combined_valid ..).mpr ⟨a1,a2⟩
  let values := combineValues (guarantee Party) (priceBlock Party) (distinctPrice Party)
    (gValues l tr) (priceAnswers price side damage base)
  have computed : Block.solved terms q.reading G H values := (combined_solved ..).mpr ⟨h1,h2⟩
  exact ⟨values,computed,price_balance l price side damage terms q.reading connectedPrice _ h2,
    blocked,block_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap G H s ok run before after ord cap link
    fault same bondOK sale act initial deal valid values legal computed⟩

def priceLeft (j : Paragraph) := gLeft j && match j with
  | ⟨.security,⟨0,_⟩⟩ | ⟨.security,⟨24,_⟩⟩ | ⟨.security,⟨26,_⟩⟩ => false
  | _ => true

theorem priceLeft_exact (P : Type) [DecidableEq P] (j : Paragraph) :
    priceLeft j = true ↔ (securityBlock P).remaining j := by
  rw [priceLeft,Bool.and_eq_true,gLeft_exact P]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change priceRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .backing,rfl⟩)
  · exact False.elim (off ⟨.inr .earnest,rfl⟩)
  · exact False.elim (off ⟨.inr .fund,rfl⟩)
  rfl

theorem count_price :
    fortyNineRows.length = 49 ∧
    (ParagraphReview.paragraphs.filter fun n => priceLeft (leader n)).length = 56 ∧
    (roots.filter priceLeft).length = 46 := ⟨rfl,rfl,rfl⟩

def inSecurity : Paragraph → Bool
  | ⟨.security,_⟩ => true
  | _ => false

theorem chapter_three (j : Paragraph) (yes : inSecurity j = true) :
    priceLeft (leader j) = false := by
  have check : ParagraphReview.paragraphs.all (fun n => !(inSecurity n && priceLeft (leader n))) = true := rfl
  have h := List.all_eq_true.mp check _ (ParagraphReview.covers j)
  simpa [yes] using h

end Obligations.Audit.BookFill
