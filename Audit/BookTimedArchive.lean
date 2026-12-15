import Audit.BookTimedPlan
namespace Obligations.Audit.BookFill.Sales.Timed
open Consistency Composition BookReadings BookChronology Identity Events Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P]

variable (ds : I → Record Id P)
local notation "U" => fun i => updated (ds i)

structure Common : Prop where
  payment : ∀ i j, samePayment (ds i).source (ds j).source → (ds i).source.p = (ds j).source.p
  snapshot : ∀ i j, sameSnapshot (ds i).source (ds j).source →
    (ds i).source.p = (ds j).source.p ∧ (ds i).rows = (ds j).rows

theorem same_files (h : Common ds) : consistentFacts U (fun _ => []) := by
  refine ⟨h.payment,?_⟩
  intro i j hit
  have eq : sameSnapshot (ds i).source (ds j).source := hit
  obtain ⟨pay,rows⟩ := h.snapshot i j eq
  have a := (calculate_exact ..).mp (ds i).read
  have b := (calculate_exact ..).mp (ds j).read
  have base := a.post
  rw [pay,b.post] at base
  have lots := a.read
  rw [rows,pay,eq.2.1,eq.2.2,b.read] at lots
  refine ⟨?_,congrArg (·.demand) pay,congrArg (·.imputation) pay,rfl⟩
  change (Summary.posted (ds i).source.p (ds i).data).file =
    (Summary.posted (ds j).source.p (ds j).data).file
  unfold Summary.posted Summary.pool
  rw [pay,← Except.ok.inj base,← Option.some.inj lots]

theorem archive105 (tie : I → I → Topic → Prop) (h : Common ds) :
    joint ds tie ↔ ∃ x, compatiblePicks U tie x :=
  family ds tie (same_files ds h)

end Obligations.Audit.BookFill.Sales.Timed
