import Audit.BookProceedsIssue
namespace Obligations.Audit.BookFill.Sales
open Origin Events
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party X : Type} {V : X → Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms) (xs : Lawsuits String Party)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (rows : List (Notice String)) (cut : Moment) (day : Nat) (s : Summary String Party)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party)
variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party (Summary.split p s))
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
variable (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (gap : Option Int)
variable (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party)
variable {second : BookDeposit.Ledger Party} (w : GroupFile second)
variable (job : WorkCase Party) (e : ExchangeCase w)
variable {Bank : Type} [DecidableEq Bank] (till : Till Party Bank)
variable (fin : Finale Party)
local notation "L" => BookBankGap.fromLedger l award loss proved limitLoss proof
set_option maxHeartbeats 3000000

noncomputable def fromNotices (archive : Archive Party) (ok : BookSanctions.valid q)
    (profile : q.reading = sarbash)
    (calculated : calculate p rows cut day q.interest.cut.day = some s)
    (pass : review (Summary.pool p s) s.lots m.effective = .consistent)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q s.base)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b)
    (act : actorOK q u) (initial : balancedBefore p)
    (deal : ResaleOK p (Summary.split p s) m s.first.sold.day cut)
    (valid : TitleOK p (Summary.split p s) m cut g acct)
    (endOK : FinalOK fin q.reading)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (document : sameDocument p (Summary.split p s) m cut g)
    (bounds : bankOK L gap = true)
    (paymentIn : payment archive.journal (debtOf p) p.suretyPayment.day = some p)
    (saleIn : Events.saleAt archive.journal (debtOf p) cut day = some (Summary.row p day s))
    (bankIn : Events.bankAt archive (bankId ⟨l,rates,loss,proved⟩) = some ⟨l,rates,loss,proved⟩)
    (courtIn : courtAt archive (courtId q) = some q)
    (amountIn : ∀ n, gap = some n → amountAt archive (bankId ⟨l,rates,loss,proved⟩) = some n) :
    Prepared archive rows q.reading := by
  have check := (calculate_exact ..).mp calculated
  have sale := realized p rows cut day s q terms profile calculated
  have posted := reconstructed p rows cut day _ s archive.journal calculated paymentIn saleIn
  let t := Events.prepare p q terms b other c a s.base cut day s.amount comparison u f closed hearing
    (Summary.pool p s) (total s.lots) s.first.sold.day (Summary.split p s) m g acct
    l candidate rates award ex pause loss proved limitLoss proof gap price side damage path attempt
    w job e till fin archive ok check.post before after ord cap link fault same bondOK sale act initial
    deal valid endOK checked clause recorded linkedTill okWork connectedPrice okPath okAttempt document
    bounds paymentIn posted bankIn courtIn amountIn
  exact ⟨t,s,m,g,fun _ _ => ⟨calculated,rfl,rfl,deal,document,pass⟩⟩

end Obligations.Audit.BookFill.Sales
