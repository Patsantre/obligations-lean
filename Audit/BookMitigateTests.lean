import Audit.BookDelegateTests
import Obligations.CreditorConduct
namespace Obligations.Audit.BookMitigate
open Damages CreditorConduct BookStaff

def review (must : Bool) (gross left : Nat) : Review Nat Nat :=
  let y := evidence (some true)
  let r := if must then Reason.sharedBreach y y y else Reason.couldMitigate y y y
  ⟨claim,4,0,.allDamages,time,none,[r],some ⟨gross,left,time⟩⟩

def netResult (must : Bool) (net prior left : Nat) :=
  (review must (net+prior) left).deduction claim 0 time time net prior

theorem once (must : Bool) (net prior left : Nat) :
    netResult must net prior left =
    if 0 < net + prior ∧ (net < left ∨ (must = true ∧ left = net + prior))
    then .error (.conflictingEntry 4) else .ok (net-left) := by
  cases must
  · change Except.map (fun x => net - x)
      (if (net+prior == 0) = true then Except.ok net else
        if (net+prior != net+prior || decide (net < left) || (false && left == net+prior)) = true
        then Except.error (Issue.conflictingEntry 4) else Except.ok left) = _
    simp
    repeat' first | rfl | omega | split
    all_goals have h : net = 0 := by omega
    all_goals subst net; simp [Except.map]
  · change Except.map (fun x => net - x)
      (if (net+prior == 0) = true then Except.ok net else
        if (net+prior != net+prior || decide (net < left) || (true && left == net+prior)) = true
        then Except.error (Issue.conflictingEntry 4) else Except.ok left) = _
    simp
    repeat' first | rfl | omega | split
    all_goals have h : net = 0 := by omega
    all_goals subst net; simp [Except.map]

def checked (must : Bool) (net prior left : Nat) :=
  if net < left then Except.error (Issue.conflictingEntry 4) else netResult must net prior left

theorem consistent (must : Bool) (net prior left : Nat) :
    checked must net prior left = .ok (net-left) ↔
      left ≤ net ∧ (must = true → 0 < net+prior → left < net+prior) := by
  unfold checked
  rw [once]
  cases must <;> split <;> simp <;> repeat' first | omega | split | simp

end Obligations.Audit.BookMitigate
