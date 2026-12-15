import Audit.BookBasisArchive
namespace Obligations.Audit.BookBasis
open BookFill BookFill.Origin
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
local notation "Rows" => (plus p b other c (withCharges p q (withOffset q x comparison (withActor q u f closed (withBond p hearing B pool cash (withIV p b cut d m S))))))
local notation "D" => rest terms Rows
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p B a b other cut day amount D



set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def atJournal := atFile p B a b other cut day amount terms q.reading Rows xs

theorem arbitrary (run : p.post = .ok out) (before : due p p.opening = .ok a)
    (after : due p (first p) = .ok b) (ord : b ≤ a)
    (now : (B).file.collectiblePrincipal day p.demand none p.imputation = .ok amount) :
    atJournal p q terms xs b other c a out cut day amount x comparison u f closed
      hearing pool cash onDay d m g acct l candidate award ex pause loss proved limitLoss proof
      gap price side damage path attempt w job e till fin ↔
    allHistories p q terms b other c a out cut day amount x comparison u f closed
      hearing pool cash onDay d m g acct l candidate award ex pause loss proved limitLoss proof
      gap price side damage path attempt w job e till fin := by
  have fixed := all_static p q b other c out cut x comparison u f closed hearing pool cash onDay
    d m g acct L gap K C fin YF
  exact (anchor105 p B a b other cut day amount terms q.reading Rows ord fixed xs).symm.trans
    (Documents.raw_by_docket p q terms b other a out cut day amount onDay d Rows
      run before after ord now fixed).symm

end Obligations.Audit.BookBasis
