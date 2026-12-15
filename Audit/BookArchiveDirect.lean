import Audit.BookArchiveComplete
import Audit.BookChoicePrepare
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem andCases {A B : Prop} {C : Sort _} (g : A ∧ B) (k : A → B → C) :
    And.casesOn (motive := fun _ => C) g k = k g.1 g.2 := by cases g; rfl

def encoded (Bank : Type) [DecidableEq Bank] (s : Source P r) :=
  ∃ form : Desk.Form P Bank, ∃ t : OriginTrace.File form r, t.start = s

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
  (gap : Option Int)
variable (price : BookDeposit.Ledger Party) (side : Bool) (damage : Nat)
variable (path : DebtPath Party) (attempt : BookCash.Attempt String Party)
variable {second : BookDeposit.Ledger Party} (w : GroupFile second)
variable (job : WorkCase Party)
variable (e : ExchangeCase w)
variable {Bank : Type} [DecidableEq Bank] (till : Till Party Bank)
variable (fin : Finale Party)

set_option maxHeartbeats 2400000
theorem encodeBuild (ok : BookSanctions.valid q)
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
    (bounds : bankOK (BookBankGap.fromLedger l award loss proved limitLoss proof) gap = true) :
    encoded Bank (Origin.build p q terms b other c a out cut day amount x comparison u f closed
    hearing pool cash onDay d m g acct l candidate rates award ex pause loss proved limitLoss proof
    gap price side damage path attempt w job e till fin ok run before after ord cap link fault same
    bondOK sale act initial deal valid endOK checked clause recorded linkedTill okWork connectedPrice
    okPath okAttempt document allowed bounds) := by
  let z : Packet Party Bank :=
    ⟨p,q,terms,other,c,cut,day,x,comparison,u,f,closed,hearing,cash,onDay,m,g,
      ⟨l,candidate,rates,award,checked,loss,proved,limitLoss,proof⟩,gap,price,side,damage,
      Intake.raw path,attempt,second,w,job,e,till,fin⟩
  let result : Result String Party := ⟨out,a,b,pool,d,amount,acct⟩
  let data : OriginTrace.Data z :=
    ⟨result,⟨linkedTill⟩,
    ⟨⟨run,before,after,ord,cap,link,bondOK,initial,sale,deal,valid⟩,
      ok,act,fault,same,clause,connectedPrice,okAttempt,⟨path,rfl,okPath⟩,okWork,endOK⟩,bounds,path,rfl,okPath,ex,pause,recorded⟩
  obtain ⟨i,row⟩ := Desk.member.mp linkedTill.checked.first
  let form := Desk.input (strip z) i
  let t : OriginTrace.File form q.reading := ⟨z,⟨rfl,row,linkedTill⟩,rfl,data⟩
  have eq : t.selected = x := (selection q ok x).2 allowed
  have change (y : Option Nat) (h : BookSanctions.allowed t.packet.q y) (a : y = x) :
      t.atChoice y h = t.atChoice x allowed := by cases a; rfl
  refine ⟨form,t,(change _ t.permitted eq).trans ?_⟩
  change (buildAt z data x allowed).source = _
  unfold buildAt
  simp only [andCases]
  <;> rfl

end Obligations.Audit.BookFill.ArchiveIntake
