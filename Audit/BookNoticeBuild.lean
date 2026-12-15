import Audit.BookNoticeIssue
namespace Obligations.Audit.BookFill.Sales.Timed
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
variable (o : Order) (n : Nat)
variable (g : DealFacts String Party) (acct : Collection String Party (initial p m o s))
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
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party)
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

set_option maxHeartbeats 3000000

noncomputable def issueFrom (archive : Archive Party) (ok : BookSanctions.valid q)
    (profile : q.reading = sarbash)
    (calculated : compute p rows cut day q.interest.cut.day m o = some (s,n))
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q s.base)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b)
    (act : actorOK q u) (priorBalance : balancedBefore p)
    (deal : ResaleOK p (initial p m o s) m s.first.sold.day cut)
    (valid : TitleOK p (initial p m o s) m cut g acct)
    (endOK : FinalOK fin q.reading)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (document : sameDocument p (initial p m o s) m cut g)
    (bounds : bankOK L gap = true)
    (paymentIn : payment archive.journal (debtOf p) p.suretyPayment.day = some p)
    (saleIn : Events.saleAt archive.journal (debtOf p) cut day = some (rowAt p day m o s))
    (bankIn : Events.bankAt archive (bankId ⟨l,rates,loss,proved⟩) = some ⟨l,rates,loss,proved⟩)
    (courtIn : courtAt archive (courtId q) = some q)
    (amountIn : ∀ n, gap = some n → amountAt archive (bankId ⟨l,rates,loss,proved⟩) = some n) :
    Issue archive rows q.reading := by
  have raw := ((compute_exact ..).mp calculated).1
  have check := (calculate_exact ..).mp raw
  have sale := initial_realized p rows cut day m o s n q terms profile calculated
  have posted := journal_entry p rows cut day _ m o s archive.journal raw paymentIn saleIn
  let t := Events.prepare p q terms b other c a s.base cut day n comparison u f closed hearing
    (Summary.pool p s) (total (s.lots.filter (includeAt m.effective o))) s.first.sold.day (initial p m o s) m g acct
    l candidate rates award ex pause loss proved limitLoss proof gap price side damage path attempt
    w job e till fin archive ok check.post before after ord cap link fault same bondOK sale act priorBalance
    deal valid endOK checked clause recorded linkedTill okWork connectedPrice okPath okAttempt document
    bounds paymentIn posted bankIn courtIn amountIn
  refine ⟨t,s,m,g,o,?_⟩
  intro x allowed
  exact ⟨calculated,rfl,deal,document,Documents.transfer_source p q terms b other c a s.base
    cut day n x comparison u f closed hearing (Summary.pool p s)
    (total (s.lots.filter (includeAt m.effective o))) s.first.sold.day (initial p m o s)
    m g acct L gap K C fin YF before after ord sale (t.compile x allowed).book.good check.post⟩

end Obligations.Audit.BookFill.Sales.Timed

