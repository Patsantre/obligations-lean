import Audit.BookFillFinalLink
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
variable {second : BookDeposit.Ledger Party} (w : GroupFile second)
local notation "J" => pluralBlock w
local notation "Y" => combineSource M (groupBlock w) (groupApart w) N (groupSource w)
variable (job : WorkCase Party)
local notation "Z" => workBundle w
local notation "U" => combineSource J (workBlock Party) (workApart w) Y (workSource job)
variable (e : ExchangeCase w)
local notation "E" => exchangeBundle w
local notation "O" => combineSource Z (exchangeBlock Party) (exchangeApart w) U (exchangeSource e)
variable {Bank : Type} [DecidableEq Bank] (till : Till Party Bank)
local notation "K" => tillBundle w till
local notation "C" => combineSource E (tillBlock till) (tillApart w till) O (tillSource till)
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
variable (fin : Finale Party)
local notation "YF" => till_last w till
local notation "T" => Block.add K C (closeRows fin K YF)
local notation "A" => withBank L gap T
local notation "S" => withTitle p d m onDay cut g acct A
local notation "D" => rest terms (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D


theorem joint105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (doc : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (bank : bankOK L gap = true) (linkedEnd : FinalLink fin till job)
    (endOK : FinalOK fin q.reading)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (connectedWork : Continuation e job) (linked : pathLink path p d m onDay cut g review)
    (separateBill : second.contract ≠ price.contract ∧ second.contract ≠ path.id)
    (verified : BookDeposit.verify second (externalRows price ++ [g.receipt,review.receipt]) =
      some (BookDeposit.totals second)) :
    works R (BookColumns.plan R W) (histories cut day) q.reading ∧
    ∃ ans : Block.values K, Block.solved terms q.reading K C ans ∧
      balancedPrice l price (fun i => ans (.inl (.inl (.inl (.inl (.inl (.inr i))))))) ∧
      pathOutcome path (fun i => ans (.inl (.inl (.inl (.inl (.inr i)))))) ∧ ans (.inl (.inl (.inl (.inl (.inl (.inl .assign)))))) ≠ .ok .transferred ∧
      (∃ pos, reviewed p d m onDay cut g review = .ok (some pos) ∧
        pos.discharged + path.running.credited.foldr (fun row total => row.2 + total) 0 +
          (estateInput path).ledger.debt.claim.quantity = (assignedValue d m).holderLeft) ∧
      second.contract ≠ price.contract ∧ second.contract ≠ path.id ∧
      sharedBalance w (fun i => ans (.inl (.inl (.inl (.inr i))))) ∧
      second.plan.paid + (BookDeposit.totals second).used + BookCoDebtors.credited w.group +
        (ans (.inl (.inl (.inl (.inr .deposit))))).credited = second.price ∧
      workConclusions job (fun i => ans (.inl (.inl (.inr i)))) ∧
      exchangeReading e q.reading (fun i => ans (.inl (.inr i))) ∧
      restoredBalance e job (fun i => ans (.inl (.inl (.inl (.inr i))))) (fun i => ans (.inl (.inr i))) ∧
      (∀ choice, tillLaw till (fun i => ans (.inr i)) choice ↔ BookSanctions.allowed q choice) ∧
      ∃ last : FinalAnswers Party, finalSolved fin terms q.reading last ∧
        finalLaw fin q.reading last ∧
        finalBalance fin till (fun i => ans (.inl (.inl (.inr i)))) (fun i => ans (.inr i)) last ∧
        (∀ other, finalSolved fin terms q.reading other → finalReport fin other = finalReport fin last) := by
  have full := (all105_closed p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct l candidate rates award ex pause loss proved limitLoss proof
    gap price side damage path attempt w job e till fin
    ok run before after ord cap link fault same bondOK sale act initial deal valid
    endOK checked clause recorded linkedTill okWork connectedPrice okPath okAttempt).mpr
      ⟨doc,allowed,bank⟩
  obtain ⟨ans,sol,priceOK,pathOK,blocked,sum,sep1,sep2,shared,balance,worked,reading,restoredOK,
      choices,_⟩ := ninetyTwo_all p q terms b other c a out cut day amount x comparison u f closed hearing
    pool cash onDay d m g acct l candidate rates award ex pause loss proved limitLoss proof
    gap price side damage path attempt review w job e till
    (closeRows fin K YF) ok run before after ord cap link fault same bondOK sale act initial deal valid
    checked clause recorded linkedTill okWork connectedPrice okPath okAttempt connectedWork
    linked separateBill verified
  have readyEnd := final_valid fin terms q.reading endOK
  obtain ⟨last,lastOK⟩ := final_exists fin terms q.reading readyEnd
  have law := final_read fin terms q.reading last endOK lastOK
  exact ⟨full,ans,sol,priceOK,pathOK,blocked,sum,sep1,sep2,shared,balance,worked,reading,
    restoredOK,choices,last,lastOK,law,final_balance fin _ till job _ _ _ linkedEnd worked
      ((choices x).mpr allowed) law,
    fun other h => final_unique fin terms q.reading readyEnd other last h lastOK⟩

end Obligations.Audit.BookFill
