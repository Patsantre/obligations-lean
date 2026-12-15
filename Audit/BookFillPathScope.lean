import Audit.BookFillPathProgram
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party X : Type} {V : X → Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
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
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party) (review : Review Party)
local notation "M" => successionBlock Party
local notation "N" => combineSource (securityBlock Party) (pathBlock Party) (pathApart Party) H
  (pathRows path price attempt)
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (s : Supply String Party (Block.fields (successionBlock Party) String Party V) (Block.remaining (successionBlock Party)))
local notation "T" => Block.add M N s
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem fiftyFour_all (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (linked : pathLink path p d m onDay cut g review) :
    ∃ ans : Block.values M, Block.solved terms q.reading M N ans ∧
      balancedPrice l price (fun i => ans (.inl (.inr i))) ∧
      pathOutcome path (fun i => ans (.inr i)) ∧ ans (.inl (.inl .assign)) ≠ .ok .transferred ∧
      (∃ pos, reviewed p d m onDay cut g review = .ok (some pos) ∧
        pos.discharged + path.running.credited.foldr (fun row total => row.2 + total) 0 +
          (estateInput path).ledger.debt.claim.quantity = (assignedValue d m).holderLeft) ∧
    (completeBook p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct L gap T ↔
    sameDocument p d m cut g ∧ ∀ files : Lawsuits String Party,
      allReady terms files q.reading s ∧
      ∃ n, (lo amount (summaryOf B cut day files) ≤ n ∧ n ≤ hi amount (summaryOf B cut day files)) ∧
      ∃ (z : BookSanctions.Result) (v : Damages.DefaultInterest.Claims String Party)
        (y : BookBankGap.Field → Int) (tail : (k : X) → V k),
        accepted q x z ∧ Witness (DefaultInterestConsistency.model String Party) q.interest v ∧
        BookBankGap.possible L gap q.reading y ∧
        allFit terms files q.reading s
          (compose32 p q b other c a cut x onDay d m g acct n z v (bankTail y (Block.append M ans tail)))) := by
  obtain ⟨a1,tr,blocked,h1⟩ := guarantee_read l candidate rates award ex pause terms q.reading checked clause recorded
  obtain ⟨base,h2,_⟩ := price_reading l price side damage terms q.reading connectedPrice
  have a2 := price_valid l price side damage terms q.reading connectedPrice
  have legal : Block.valid terms q.reading G H := (combined_valid ..).mpr ⟨a1,a2⟩
  let values := combineValues (guarantee Party) (priceBlock Party) (distinctPrice Party)
    (gValues l tr) (priceAnswers price side damage base)
  have computed : Block.solved terms q.reading G H values := (combined_solved ..).mpr ⟨h1,h2⟩
  have a3 := path_legal path price attempt terms q.reading okPath okAttempt
  obtain ⟨answers,solution⟩ := path_exists path price attempt terms q.reading okPath okAttempt
  let results := combineValues (securityBlock Party) (pathBlock Party) (pathApart Party) values answers
  have admissible : Block.valid terms q.reading M N := (combined_valid ..).mpr ⟨legal,a3⟩
  have complete : Block.solved terms q.reading M N results := (combined_solved ..).mpr ⟨computed,solution⟩
  exact ⟨results,complete,price_balance l price side damage terms q.reading connectedPrice _ h2,
    path_read path price attempt terms q.reading okPath okAttempt _ solution,blocked,
    path_balance path p d m onDay cut g review okPath linked,
    block_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct L gap M N s ok run before after ord cap link
    fault same bondOK sale act initial deal valid results admissible complete⟩

def pathLeft (j : Paragraph) := priceLeft j && match j with
  | ⟨.succession,⟨11,_⟩⟩ | ⟨.succession,⟨12,_⟩⟩ | ⟨.succession,⟨13,_⟩⟩
  | ⟨.succession,⟨14,_⟩⟩ | ⟨.succession,⟨15,_⟩⟩ => false
  | _ => true

theorem pathLeft_exact (P : Type) [DecidableEq P] (j : Paragraph) :
    pathLeft j = true ↔ (successionBlock P).remaining j := by
  rw [pathLeft,Bool.and_eq_true,priceLeft_exact P]
  constructor
  · rintro ⟨⟨need,off⟩,test⟩
    refine ⟨need,?_⟩
    rintro ⟨(i|i),e⟩
    · exact off ⟨i,e⟩
    change pathRoot i = j at e
    subst j
    cases i <;> contradiction
  rintro ⟨need,off⟩
  refine ⟨⟨need,?_⟩,?_⟩
  · rintro ⟨i,e⟩
    exact off ⟨.inl i,e⟩
  split
  · exact False.elim (off ⟨.inr .move,rfl⟩)
  · exact False.elim (off ⟨.inr .defence,rfl⟩)
  · exact False.elim (off ⟨.inr .act,rfl⟩)
  · exact False.elim (off ⟨.inr .heir,rfl⟩)
  · exact False.elim (off ⟨.inr .contract,rfl⟩)
  rfl

theorem count_path :
    fiftyFourRows.length = 54 ∧
    (ParagraphReview.paragraphs.filter fun n => pathLeft (leader n)).length = 51 ∧
    (roots.filter pathLeft).length = 41 := ⟨rfl,rfl,rfl⟩

def middle : Paragraph → Bool
  | ⟨.security,_⟩ | ⟨.succession,_⟩ => true
  | _ => false

theorem chapters_three_four (j : Paragraph) (yes : middle j = true) :
    pathLeft (leader j) = false := by
  have check : ParagraphReview.paragraphs.all (fun n => !(middle n && pathLeft (leader n))) = true := rfl
  have h := List.all_eq_true.mp check _ (ParagraphReview.covers j)
  simpa [yes] using h

end Obligations.Audit.BookFill
