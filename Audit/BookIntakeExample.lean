import Audit.BookIntakeCatalog
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Examples
open ChargeTests BookSanctionTests
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over award2 rates check2)
open BookCashContractTests (j)
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def sample (t : BookSanctions.Terms String String) (wish : Option Nat) (delta : Option Int)
    (cash day : Nat) : Packet String Nat :=
  ⟨limited,ctx t,⟨none,.prohibited⟩,100,c,endDate,day,wish,40,
    staff,evidence true,none,ordinary,cash,5,provedIV,enteredIV,
    ⟨L over,"кандидат",rates,award2,check2,50,none,by decide,by intro _ h; contradiction⟩,
    delta,invoice,true,50,raw initialPath,j,
    secondBill,groupCase,repair,returned,atCounter t,ChargeTests.finish true true true true .deathFirst⟩

theorem checked (t : BookSanctions.Terms String String) (wish : Option Nat) (delta : Option Int)
    (cash day : Nat) (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t)) :
    LocalChecks (sample t wish delta cash day) :=
  ⟨counter_open t kind ok⟩

def pair (n : Nat) (a b : Int) : Bool → Packet String Nat
  | false => sample pending (some n) (some a) 300 8
  | true => sample policy none (some b) 700 9

theorem checked_pair (n : Nat) (a b : Int) (i) : LocalChecks (pair n a b i) := by
  cases i
  · exact checked _ _ _ _ _ (.inl rfl) BookSanctionTests.before
  exact checked _ _ _ _ _ (.inr (.inr rfl)) BookSanctionTests.checked

def verdict (locked : Bool) (n : Nat) (a b : Int) :=
  screen (pair n a b) (fun _ => locked) [false,true]

theorem verdict_exact (locked : Bool) (n : Nat) (a b : Int) :
    verdict locked n a b = none ↔ complete (pair n a b) (fun _ => locked) sarbash :=
  sarbash105 _ _ _ (by intro i; cases i <;> simp) (checked_pair n a b) (by intro i; cases i <;> rfl)

end Examples
end Obligations.Audit.BookFill.Intake
