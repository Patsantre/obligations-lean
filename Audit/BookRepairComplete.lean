import Audit.BookRepairGlobal
namespace Obligations.Audit.BookRepairDefault
open BookFill BookFill.ChargeTests
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable
  (p : ConsecutivePayments String String) (q : BookSanctions.Case String String)
  (terms : Terms) (xs : Lawsuits String String)
variable (b other : Nat) (c : BookPayments.Contract) (a : Nat)
  (out : PostedPayments String String) (cut : Moment) (day amount : Nat)
variable (x : Option Nat) (comparison : Nat)
variable (u : PerformerConsistency.History String String) (f : Moment → Responsibility.Facts String)
  (closed : Option Moment)
variable (hearing : Surety.Hearing String String) (pool : Surety.Balances) (cash : Nat)
variable (onDay : Nat) (d : Surety.Distribution)
local notation "B" => receive out onDay d
variable (m : Resale String String)
variable (g : DealFacts String String) (acct : Collection String String d)
variable (bank : BookBankGap.Case) (gap : Option Int)
variable {second : BookDeposit.Ledger String} (w : GroupFile second)
variable (prior : (pluralBlock w).Source) (e : ExchangeCase w)
variable {Bank : Type} [DecidableEq Bank] (till : Till String Bank)
variable (fin : Finale String)
local notation "K" => tillBundle w till
local notation "A" => source w prior e till repair
local notation "H" => source w prior e till hypotheticalRepair
local notation "Exceptions" => onLeft (onLeft (onRight changed))
variable (query : Block.values (tillBundle w till) → Prop)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem repair105 (ok : BookSanctions.valid q)
    (run : p.post = .ok out) (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (cap : b ≤ principal p) (link : sameClaim p q out)
    (fault : faultOK q f closed) (same : connected q u f closed)
    (bondOK : heard p hearing = .ok b) (sale : Realized p q terms out cut day amount pool cash onDay d)
    (act : actorOK q u) (initial : balancedBefore p) (deal : ResaleOK p d m onDay cut)
    (valid : TitleOK p d m cut g acct)
    (base : Block.valid terms q.reading (pluralBlock w) prior) (tillOK : TillOK till q.reading)
    (safe : BookRepairDefault.outside K Exceptions query) :
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap K A fin (till_last w till) query ↔
    observed p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap K H fin (till_last w till) query := by
  have legal (job : WorkCase String) (h : WorkOK job) :
      Block.valid terms q.reading K (source w prior e till job) := by
    unfold source
    exact (combined_valid ..).mpr ⟨(combined_valid ..).mpr
      ⟨(combined_valid ..).mpr ⟨base,work_valid job _ _ h⟩,exchange_valid e _ _⟩,
      till_valid till _ _ tillOK⟩
  exact transfer105 p q terms b other c a out cut day amount x comparison u f closed hearing
      pool cash onDay d m g acct bank gap K A H fin (till_last w till) Exceptions query
    ok run before after ord cap link fault same bondOK sale act initial deal valid
    (legal repair repairOK) (legal hypotheticalRepair hypotheticalRepairOK)
    (throughTill terms q.reading w prior e till) safe

end Obligations.Audit.BookRepairDefault
