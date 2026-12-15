import Audit.BookUndueHeir
namespace Obligations.Audit.BookUndue
open Formation BookCoincide
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def stamp (day : Nat) : Moment := ⟨day,0⟩
def found (day : Nat) := Evidence.decided true (stamp day)
def proof (n : Nat) : Proof := ⟨n,found 13,found 13,found 13⟩
def refund (n : Nat) : Row :=
  ⟨"часть","возврат",⟨12,3⟩,⟨"Ц","наследник",n⟩⟩
def examine (x : Nat) (p : Proof) (rows : List Row) :=
  balance (payment x 15 (some 115)) p (stamp 13) (stamp 13) rows

theorem duplicate (t : Transfer) (cut : Moment) (r : Row) (same : r.right = t.id)
    (after : t.time.before r.time = true) (visible : cut.before r.time = false) :
    through t cut [r,r] = .ok [r] := by
  simp [through,ClaimTransfer.rowsThrough,forIn,List.forIn,List.forIn.loop,
    bind,Except.bind,pure,Except.pure,ClaimTransfer.insertRow,List.find?,same,after,visible]

theorem cases_checked :
    examine 110 (proof 6) [refund 2] = .ok 4 ∧
    examine 110 (proof 6) [refund 2,refund 2] = .ok 4 ∧
    examine 110 (proof 6) [refund 6] = .ok 0 ∧
    examine 110 (proof 6) [refund 7] = .error .excessive ∧
    examine 110 (proof 6) [refund 2,refund 3] = .error (.journal .conflict) ∧
    examine 110 (proof 11) [] = .error (.assessment .inconsistent) ∧
    examine 110 {proof 6 with mistaken := .pending} [] = .error (.assessment .unknown) ∧
    examine 110 {proof 6 with ungrounded := found 14} [] = .error (.assessment .unknown) ∧
    examine 110 {proof 6 with ungrounded := .decided false (stamp 13)} [] = .error (.assessment .rejected) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def source := origin (payment 110 15 (some 115)) (proof 6)
theorem sample : certified 110 15 (some 115) (proof 6) [refund 2] [source] 4 :=
  ⟨rfl,rfl⟩

end Obligations.Audit.BookUndue
