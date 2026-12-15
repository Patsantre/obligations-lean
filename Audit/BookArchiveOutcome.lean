import Audit.BookArchiveSettlement
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions BookSuretyPayment
variable (src : I → Source P r) (fixed : I → Prop) (edge : Portfolio.Links I)
  (scope : (I → Lawsuits String P) → Prop)
local notation "M" => simultaneous105 (books src) edge scope (ties src)

def fullOutcome :=
  (∃ u, (M).admissible u) ∧
  ∀ u, (M).admissible u → ∃ z, Witness M u z ∧ ∀ k : Point scope, ∀ q : Paragraphs.Paragraph,
      Sales.Timed.accepted (query (books src k.2) (u.history k) q) (reply (books src k.2) (z k) q) ∧
      ((∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔ Universal.hasGap (query (books src k.2) (u.history k) q))

theorem full_exact : fullOutcome src edge scope ↔ JointlyRealizable M := by
  constructor
  · intro h u ok
    obtain ⟨z,w,_⟩ := h.2 u ok
    exact ⟨z,w⟩
  intro joint
  refine ⟨⟨⟨_,⟨0,0⟩,⟨0,0⟩,r⟩,rfl,rfl⟩,?_⟩
  intro u ok
  obtain ⟨z,w⟩ := joint u ok
  refine ⟨z,w,?_⟩
  intro k q
  let d := books src k.2
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q
    (stamp d.cut d.day (u.history k))
  have base : Witness (Portfolio.combined (fun k : Point scope => planOf (books src k.2))
      (within edge scope) (fun h => h = localHistory scope)) u z := ⟨w.1.1.1,w.2⟩
  exact ⟨Sales.Timed.answers d _ _ (((Portfolio.witness_iff ..).mp base).2 k) q,
    fun ⟨c,x⟩ => ⟨c,x.2⟩,fun ⟨c,x⟩ => ⟨c,on,x⟩⟩

def solution (Bank : Type) [DecidableEq Bank] :=
  ∃ next, settlement src fixed next ∧ (∀ i, reissued Bank (src i) (next i)) ∧ fullOutcome next edge scope

theorem solution_exact (made : ∀ i, Produced B (src i)) (live : ∃ h, scope h) :
    solution src fixed edge scope B ↔
      (overlap src fixed ∧ sameParts src) ∧ worldRanges (books src) edge scope := by
  simp only [solution,full_exact,producedLinked105 src fixed made edge scope live]

end Obligations.Audit.BookFill.ArchiveIntake
