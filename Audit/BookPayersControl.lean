import Audit.BookPayersCertified
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine String)) (cs : List (Row String))

open BookTransferLog (Back Refund Report merge check state through stamp)
open BookBankGap (actual)
open BookCoercion (Reading)
open BookAuthorArchive (Queries)
open IndependentGuarantee.BeneficiaryLiability (Causation)
variable (zs : List (Slice String)) (mode : Reading) (date : Bool) (d : Int)
  (court : Nat) (qs : Queries) (xs : List Back) (ys : List Refund) (rs : Report)
  (x : Nat) (c : Causation) (u v : Nat)
open IndependentGuarantee.BeneficiaryLiability
open BookTransferLog (points timeline account)
open BookUnified (ledger105 burden)

open BookAuthorArchive (fee)
open BookTransferLog (first second known compensation refund expense)

def altered := lines.map (fun l => if l.demand = "т" then {l with paid := 449} else l)

def full (book : List (RecoveryLine String)) (returns : List (Row String)) :=
  jointCheck book returns mode date 15 (fee mode) [] [first,second]
    [compensation ⟨17,1⟩ 26,refund 12,expense] known 7 (.attributable .unjustifiedDemand) 3 12

theorem paid_matters :
    accepted altered stages ∧ full mode date lines stages = true ∧
      full mode date altered stages = false ∧ full mode date lines delayed = false := by
  refine ⟨rfl,?_⟩
  cases mode <;> cases date <;> decide

theorem simultaneous :
    ∃ slices, aligned lines stages "т" slices mode date 15 (fee mode) [] [first,second]
      [compensation ⟨17,1⟩ 26,refund 12,expense] known 7 (.attributable .unjustifiedDemand) 3 12 ∧
      consistentShares 15 [first,second] [compensation ⟨17,1⟩ 26,refund 12,expense] known 7
        (.attributable .unjustifiedDemand) ∧
      original lines 15 [first,second] [compensation ⟨17,1⟩ 26,refund 12,expense] known 7
        (.attributable .unjustifiedDemand) 3 12 :=
  (certified105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ order).mp (paid_matters mode date).2.1

end Obligations.Audit.BookPayers
