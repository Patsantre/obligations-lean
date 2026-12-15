import Audit.BookSharedRangeLedger
namespace Obligations.Audit.BookSharedRange
open BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookFill BookFill.Origin
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Party : Type}
variable [DecidableEq Party]
  (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)

variable (m : Resale String Party)
variable (g : DealFacts String Party) (acct : Collection String Party d)
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
variable (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (delta : Int) (records : List (List Point))
variable (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party)
variable {second : BookDeposit.Ledger Party} (w : GroupFile second)
variable (job : WorkCase Party)
variable (e : ExchangeCase w)
variable {Bank : Type} [DecidableEq Bank] (till : Till Party Bank)
variable (fin : Finale Party)

theorem shared105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (endOK : FinalOK fin q.reading)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt) :
    (BookGround.verified105 p q terms b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m g acct l candidate award ex pause loss proved limitLoss proof
    (some delta) price side damage path attempt w job e till fin ∧
      sameCurve l award loss proved limitLoss proof records delta) ↔
    BookSanctions.allowed q x ∧
      ∃ i, summary (data l award loss proved) records = some i ∧ i.1 ≤ delta ∧ delta ≤ i.2 := by
  have separate := checked.2.2.2.2.2.2.2
  have base := BookGround.check_verified105 p q terms b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m g acct l candidate rates award ex pause loss proved limitLoss proof
    (some delta) price side damage path attempt w job e till fin ok run before after ord cap link fault same
    bondOK sale act initial deal valid endOK checked clause recorded linkedTill okWork connectedPrice
    okPath okAttempt
  rw [base,Origin.check_exact _ _ ok,← fits _ _ _ _ _ _ _ _ separate]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,passes _ _ _ _ _ _ _ _ h.2⟩,h.2⟩⟩

end Obligations.Audit.BookSharedRange
