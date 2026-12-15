import Audit.BookIntakeAll
import Audit.BookIntakeTests
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Examples
open Versions
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def series (i : Nat × Bool) := pair i.1 17 17 i.2
def locked (b : Bool) (_ : Nat × Bool) := b

theorem infinite105 : complete series (locked false) sarbash := by
  obtain ⟨single,compatible⟩ := (characterization _ _ _).mp example105
  have same (i : Nat × Bool) : row (series i) false = row (pair 15 17 17 i.2) false := by
    obtain ⟨n,b⟩ := i
    cases b <;> rfl
  apply (characterization _ _ _).mpr
  constructor
  · intro i
    have read (n : Nat) (b : Bool) : (pair n 17 17 b).q.reading = sarbash := by cases b <;> rfl
    have ok := (admission _ (checked_pair 15 17 17 i.2) (read 15 i.2)).mpr (single i.2)
    apply (admission _ (checked_pair i.1 17 17 i.2) (read i.1 i.2)).mp
    obtain ⟨n,b⟩ := i
    cases b <;> exact ok
  intro i j
  change Catalog.compatibleRows (row (series i) false) (row (series j) false)
  rw [same i,same j]
  exact compatible i.2 j.2

theorem series_check (i j : Nat × Bool) :
    checkTwo series (locked false) sarbash i j = true :=
  pair_required _ _ _ infinite105 i j

theorem freeze_fails : ¬complete series (locked true) sarbash :=
  fun ok => frozen (Intake.restrict _ _ _ (fun b => (15,b)) ok)

end Examples
end Obligations.Audit.BookFill.Intake
