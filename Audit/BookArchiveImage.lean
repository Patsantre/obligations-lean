import Audit.BookArchiveDirect
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxHeartbeats 2600000
inductive Produced {Party : Type} [DecidableEq Party] (Bank : Type) [DecidableEq Bank]
    : {profile : Profile} → Source Party profile → Prop where
  | make (p : ConsecutivePayments String Party) (q : BookSanctions.Case String Party)
  (terms : Terms)
    (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String Party) (cut : Moment) (day amount : Nat)
    (x : Option Nat) (comparison : Nat)
    (u : PerformerConsistency.History String Party) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
    (hearing : Surety.Hearing String Party) (pool : Surety.Balances) (cash : Nat)
    (onDay : Nat) (d : Surety.Distribution)
    (m : Resale String Party)
    (g : DealFacts String Party) (acct : Collection String Party d)
    (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
    (ex : IndependentGuarantee.Examination.Report String Party)
  (pause : IndependentGuarantee.GuaranteeResponse.Suspension String)
    (loss : Nat) (proved : Option Shares) (limitLoss : loss ≤ l.contract.paid)
  (proof : ∀ sh, proved = some sh → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss sh)
  (gap : Option Int)
    (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
    (path : DebtPath Party) (attempt : BookCash.Attempt String Party)
    (second : BookDeposit.Ledger Party) (w : GroupFile second)
    (job : WorkCase Party)
    (e : ExchangeCase w)
    (till : Till Party Bank)
    (fin : Finale Party)
    (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (endOK : FinalOK fin q.reading)
    (checked : BookBank.inspected l candidate rates award)
    (clause : terms.clause = .prohibited) (recorded : resumed l ex pause)
    (linkedTill : TillLink till q) (okWork : WorkOK job) (connectedPrice : linkedPrice l price) (okPath : PathOK path) (okAttempt : AttemptOK price attempt)
    (document : sameDocument p d m cut g) (allowed : BookSanctions.allowed q x)
    (bounds : bankOK (BookBankGap.fromLedger l award loss proved limitLoss proof) gap = true) : Produced Bank (Origin.build p q terms b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m g acct l candidate rates award ex pause loss proved limitLoss proof
    gap price side damage path attempt w job e till fin ok run before after ord cap link fault same
    bondOK sale act initial deal valid endOK checked clause recorded linkedTill okWork connectedPrice
    okPath okAttempt document allowed bounds)


theorem builtDirect (z : Packet P B) (d : OriginTrace.Data z)
    (y : Option Nat) (allowed : BookSanctions.allowed z.q y) :
    Produced B (buildAt z d y allowed).source := by
  let v := d.result
  have good := d.input
  obtain ⟨good,court,actor,fault,connected,clause,priceOK,attemptOK,_,jobOK,finOK⟩ := good
  obtain ⟨run,before,after,ord,cap,link,bond,initial,sale,deal,title⟩ := good
  unfold buildAt
  simp only [andCases]
  exact Produced.make z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    y z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    d.report d.pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage d.path z.attempt z.second z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    d.event d.checks.till jobOK priceOK d.accepted attemptOK (document_forced z.p v.split z.transfer z.onDay z.cut z.deal v.account deal title) allowed d.bounds

theorem atChoiceDirect {form : Desk.Form P B} (d : OriginTrace.File form r)
    (x : Option Nat) (ok : BookSanctions.allowed d.packet.q x) :
    Produced B (d.atChoice x ok) := by
  obtain ⟨p,h,read,w⟩ := d
  subst r
  exact builtDirect p w x ok

theorem direct_exact (Bank : Type) [DecidableEq Bank] (s : Source P r) :
    Produced Bank s ↔ encoded Bank s := by
  constructor
  · intro h
    cases h
    apply encodeBuild <;> assumption
  rintro ⟨form,d,rfl⟩
  exact atChoiceDirect d d.selected d.permitted

end Obligations.Audit.BookFill.ArchiveIntake
