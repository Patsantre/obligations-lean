import Audit.BookDirectionLogReserve
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]

open BookPayers (day lines wires otherFirst targetFirst namedToday)
open BookTransferLog (first second compensation refund expense known)

def trace (x : Except Gap (List (Posting String))) : Except Gap (List (Nat × Nat)) :=
  x.map fun ps => ps.map fun p => (p.share "т",p.share "д")

def one : List (Instruction String) := [⟨⟨day,.principal,none,420⟩,"т","д",otherFirst⟩]

theorem change :
    trace (solve lines (wires false) .current one) = .ok [(390,30)] ∧
    trace (solve lines (wires true) .current one) = .error .account ∧
    trace (solve lines (wires true) .reserve one) = .ok [(420,0)] ∧
    trace (solve lines namedToday .current one) = .ok [(420,0)] := by exact ⟨rfl,rfl,rfl,rfl⟩

def two (n m : Nat) : List (Instruction String) :=
  [⟨{first.2 with demand := none,amount := n},"т","д",targetFirst⟩,
   ⟨{second.2 with demand := none,amount := m},"т","д",targetFirst⟩]

def trial (n m : Nat) (t : Moment) (rd : Reading) (mode : BookCoercion.Reading) (date : Bool) :=
  bank lines ((two n m).map Instruction.row) rd (two n m) mode date 15
    (BookAuthorArchive.fee mode) [] [first,second] [compensation t 26,refund 12,expense]
    known 7 (.attributable .unjustifiedDemand) 3 12

theorem paidTwice (rd : Reading) (mode : BookCoercion.Reading) (date : Bool) :
    trial 410 10 ⟨17,1⟩ rd mode date = true := by
  cases rd <;> cases mode <;> cases date <;> decide

end Obligations.Audit.BookDirectionLog
