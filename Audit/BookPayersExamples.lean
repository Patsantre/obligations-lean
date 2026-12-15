import Audit.BookPayersJoint
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

open BookCoercion (Reading)
open BookAuthorArchive (fee)
open BookTransferLog (refund expense compensation)
def day : Surety.Moment := ⟨15,1⟩
def lines : List (RecoveryLine String) :=
  [⟨⟨14,1⟩,"т",450,420⟩,⟨⟨14,2⟩,"д",30,30⟩]
def wires (held : Bool) : List (Row String) :=
  [⟨day,.principal,none,420⟩] ++
    if held then [⟨⟨16,1⟩,.principal,some "д",30⟩] else []
def example105 (held : Bool) (mode : Reading) (date : Bool) :=
  integrated lines (wires held) day "т" "доля" mode date 15 (fee mode) []
    [compensation ⟨17,1⟩ 26,refund 12,expense] [] 7 (.attributable .unjustifiedDemand) 3 12

theorem time (held : Bool) : singleDate (wires held) day := by
  cases held <;> simp [singleDate,ReturnRegister.free,wires,ReturnRegister.put]

theorem order : CapitalSweep.Newest lines.reverse := by
  simp [lines,List.reverse_cons,CapitalSweep.Newest,Surety.Moment.before]

theorem member (held : Bool) : "т" ∈ ReturnRegister.ids lines (wires held) := by
  cases held <;> decide

theorem examples105 (held : Bool) (mode : Reading) (date : Bool) : example105 held mode date := by
  have no : "т" ∉ (wires held).filterMap Reimbursement.demand := by cases held <;> decide
  unfold example105
  rw [←exact105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ order (time held) (member held) no]
  cases held <;> cases mode <;> cases date <;> decide

end Obligations.Audit.BookPayers
