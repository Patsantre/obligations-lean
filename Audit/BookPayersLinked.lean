import Audit.BookPayersTogether
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (i : K) (zs : List (Slice K)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)

open BookTransferLog (first second known compensation refund expense)
open BookAuthorArchive (fee)

def stages : List (Row String) :=
  [⟨⟨17,1⟩,.principal,none,10⟩,⟨⟨15,1⟩,.principal,none,415⟩,⟨⟨16,1⟩,.surety,none,25⟩]

def distribution (early late : Nat) : List (Slice String) :=
  [(⟨⟨15,1⟩,.principal,none,415⟩,early),(⟨⟨16,1⟩,.surety,none,25⟩,0),
    (⟨⟨17,1⟩,.principal,none,10⟩,late)]

def trial (early late : Nat) :=
  aligned lines stages "т" (distribution early late) mode date 15 (fee mode) [] [first,second]
    [compensation ⟨17,1⟩ 26,refund 12,expense] known 7 (.attributable .unjustifiedDemand) 3 12

theorem dated105 : trial mode date 410 10 ∧ ¬ trial mode date 411 9 := by
  unfold trial
  rw [←all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ order,←all105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ order]
  cases mode <;> cases date <;> decide

theorem sameEnd :
    completes lines stages "т" (distribution 410 10) ∧
    completes lines stages "т" (distribution 411 9) ∧
    seen (distribution 410 10) actual.cut = 420 ∧ seen (distribution 411 9) actual.cut = 420 ∧
    seen (distribution 410 10) ⟨16,2⟩ = 410 ∧ seen (distribution 411 9) ⟨16,2⟩ = 411 := by
  have m : "т" ∈ ids lines stages := by decide
  rw [←inspect_iff _ _ _ m,←inspect_iff _ _ _ m]
  decide

end Obligations.Audit.BookPayers
