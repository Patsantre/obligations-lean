import Audit.BookTraceMarkConflict
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Compare
open Surety.Deadline

def lateRow (x : Nat) : Mark := ⟨⟨8,0⟩,.court,⟨x,x+200⟩⟩
def datedPlan (b : Bool) : Marking :=
  ⟨1,⟨.fixed,10⟩,[lateRow (if b then 0 else 200),row 0,row (if b then 200 else 0)]⟩

theorem datedWell (i : Bool) : marksWellFormed (datedPlan i) := by
  intro x hx
  simp only [datedPlan,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact Nat.le_add_right _ _

theorem ignored (out : PostedPayments Id Party) (cut : Moment) (day amount : Nat)
    (x : Surety.Filing Id Party) (xs : Lawsuits Id Party) (late : cut.before x.atTime = true) :
    docket out cut day amount (x::xs) = docket out cut day amount xs := by
  have skip : step out.file cut day x ⟨0,0,0⟩ = .ok (.yield ⟨0,0,0⟩) := by
    simp [step,late]
  unfold docket summaryOf scan
  rw [List.forIn_cons,skip]
  rfl

theorem ignore_packet (p : Packet Party Bank) (f : Desk.Form Party Bank)
    (read : Desk.readForm f = some (strip p))
    (x : Surety.Filing String Party) (xs : Lawsuits String Party) (late : p.cut.before x.atTime = true) :
    extractRequest f (x::xs) = extractRequest f xs := by
  unfold extractRequest
  rw [read]
  simp only [decode_strip]
  cases processing p with
  | none => rfl
  | some v => exact congrArg some (ignored (receive v.out p.onDay v.split) p.cut p.day v.amount x xs late)

theorem same_read (p : Packet String Nat) (f : Desk.Form String Nat)
    (read : Desk.readForm f = some (strip p)) (late : p.cut.before ⟨8,0⟩ = true) :
    requestList (fun _ : Unit => f) origin (fun j => brief f (datedPlan j)) =
      requestList (fun _ : Unit => f) origin (fun j => brief f (plan j)) := by
  funext i
  have eq := ignore_packet p f read
    (shortForm f (lateRow (if i then 0 else 200))) (brief f (plan i)) late
  exact congrArg (fun o : Option Request => o.getD ⟨⟨0,0,0,0⟩,⟨0,0⟩,⟨0,0⟩,()⟩) eq

theorem datedQuestions :
    requestList form origin (fun j => brief (form ()) (datedPlan j)) = questions :=
  same_read (Examples.series (15,false)) (form ())
    ((Desk.read_exact _ _).mpr (Examples.originals (15,false))) rfl

theorem datedResult (i : Bool) : assessed (form ()) (datedPlan i) (questions i) = rangeAt i := by
  cases i
  · rw [once,concrete]
    rfl
  rw [twice,← same,concrete]
  rfl

theorem dated_iff (mode : Detail) :
    markedSolution form (fun _ => false) origin datedPlan mode (fun _ => True) ↔ mode = .dated := by
  rw [separates datedPlan mode datedWell datedQuestions datedResult]
  cases mode
  · exact ⟨fun h => (h rfl).elim,fun h => by contradiction⟩
  · exact ⟨fun h => (h ((sameDetail_exact .portions (datedPlan false) (datedPlan true)).mp rfl)).elim,fun h => by contradiction⟩
  refine ⟨fun _ => rfl,?_⟩
  intro _ eq
  have bad := (sameDetail_exact .dated _ _).mpr eq
  contradiction

end Compare
end OriginTrace
end Obligations.Audit.BookFill.Intake
