import Audit.BookRobustIntegration
namespace Obligations.Audit.BookProbate
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)
abbrev Rows := (pathBlock String).values

def revalue (v : Option Nat) : DebtPath String :=
  {continued with estate := {continued.estate with value := v}}

def readAt (v : Option Nat) := (estateInput (revalue v)).ledger.balance
  inheritedPlan.cut inheritedPlan.known (fun _ n => n)

def account (n : Nat) : StatutoryDebt.Balance String Nat :=
  ⟨.passed,some ⟨11,0⟩,80,some n,(Money.paymentDuty "наследник" "Ц" id n).toList⟩

theorem original : readAt (some 85) = .ok (account 50) := by rfl
theorem unpriced : readAt none = .error .valuation := by rfl

theorem revised_ok (v : Option Nat) : PathOK (revalue v) :=
  ⟨path_ok.positive,path_ok.start,path_ok.clock,path_ok.distinct,path_ok.incoming,
   path_ok.different,path_ok.consent,path_ok.posted,path_ok.mode,path_ok.time,path_ok.later,
   path_ok.occurred,path_ok.knowledge,path_ok.accepted,path_ok.visible,path_ok.creditor,
   path_ok.predecessor,path_ok.dated,path_ok.fresh,path_ok.journal⟩

def outcome (v : Option Nat) (y : Rows) :=
  Block.solved terms₀ sarbash (pathBlock String) (pathRows (revalue v) invoice j) y

def observed (y : Rows) := (y .heir).2.2 (fun _ n => n)

theorem exact_row (v : Option Nat) (y : Rows) (h : outcome v y) : observed y = readAt v := by
  have p := path_read _ _ _ _ _ (revised_ok v) attempt_ok y h
  exact (p.2.2.2.2.2.2.2.1 []).symm

end Obligations.Audit.BookProbate
