import Audit.BatchParagraphs
import Audit.BatchLiabilityTests

namespace Obligations.Audit.BatchParagraphTests
open BatchLiabilityTests BatchParagraphs Consistency Composition

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def requests (_ : Unit) := query
def assessment : Assessment (Input String) Unit := ⟨(book,notices),seen,seen,()⟩

theorem example_case : (model requests seen).admissible assessment ∧
    ∃ o, Witness (model requests seen) assessment o ∧ o.ledger = ledger ∧
      (o.views ()).1 = 500 ∧ (o.views ()).2.interest = .ok 3 ∧
      (o.views ()).2.damages = .ok 17 ∧ o.losses () = ⟨20,0,0,0⟩ := by
  obtain ⟨v,j,interest,damages⟩ := combined
  refine ⟨(BatchParagraphs.admissible ..).mpr ⟨rfl,
    (BatchLiability.criterion seen book notices seen requests).mpr ⟨_,j⟩⟩,?_⟩
  let o : Outcome Unit String := ⟨ledger,fun _ => (500,v),fun _ => details.loss⟩
  refine ⟨o,(BatchParagraphs.exact ..).mpr ⟨j,?_⟩,rfl,rfl,interest,damages,rfl⟩
  exact fun _ => ⟨details,⟨rfl,history,posted,rfl⟩,BatchLiabilityTests.admissible,rfl⟩

theorem no_other_balance (o : Outcome Unit String) (w : Witness (model requests seen) assessment o) :
    (o.views ()).1 ≠ 501 := by
  obtain ⟨p,h,_,balance,_⟩ := example_case.2
  rw [determined requests seen assessment o p w h,balance]
  decide

end Obligations.Audit.BatchParagraphTests
