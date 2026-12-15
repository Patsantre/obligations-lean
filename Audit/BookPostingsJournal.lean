import Audit.BookPostingsFields
namespace Obligations.Audit.BookPostings
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

def changeRows (v : Option Nat) (main extra : List (BookCash.Paid String)) : DebtPath String :=
  {continued with estate := {inheritedPlan with value := v, payments := main, other := extra}}

def line (p : Nat) : BookCash.Paid String := ⟨"часть",⟨12,1⟩,p⟩
def other (e : Nat) : BookCash.Paid String := ⟨"другой долг",⟨12,2⟩,e⟩
def file (p e : Nat) (v : Option Nat) := changeRows v [line p] [other e]

variable (p e : Nat) (v : Option Nat)
theorem valid : PathOK (file p e v) :=
  ⟨path_ok.positive,path_ok.start,path_ok.clock,path_ok.distinct,path_ok.incoming,
   path_ok.different,path_ok.consent,path_ok.posted,path_ok.mode,path_ok.time,path_ok.later,
   path_ok.occurred,path_ok.knowledge,path_ok.accepted,path_ok.visible,path_ok.creditor,
   path_ok.predecessor,rfl,rfl,rfl⟩

theorem linked : pathLink (file p e v) limited splitSale provedIV 5 endDate enteredIV examined :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,continued_link.2.2.2.2.2.2⟩

def charged := min p 100
def left := 100 - charged p
def spent := charged p + e
def amount := (StatutoryDebt.Holder.mk "наследник" (.estate v)).amount (left p) (spent p e)
def receipt (n : Nat) : StatutoryDebt.Balance String Nat :=
  ⟨.passed,some ⟨11,0⟩,left p,some n,(Money.paymentDuty "наследник" "Ц" id n).toList⟩
def finishCharge (n : Nat) : StatutoryDebt.Balance String Nat :=
  {receipt p n with recoverable := some (min (left p) (0+n))}

end Obligations.Audit.BookPostings
