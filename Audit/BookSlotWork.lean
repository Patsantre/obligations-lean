import Audit.BookSlotHolder
import Audit.BookImputeTests
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

open BookElection BookFill BookFill.ChargeTests BookCoercion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "F" => BookCashElectionTests.file
local instance canSelect : DecidablePred (options F).available :=
  fun p => inferInstanceAs (Decidable (p = (pair F).main ∨ p = (pair F).substitute))

abbrev Records := List (Row (Content Act))
def entries (rs : Records) := validRows (options F) (limit F) {} (F).formed (F).requested rs

def confirms (rs : Records) := entries rs ≠ [] ∧
  ∀ x ∈ entries rs, x.pick.selected ≠ (pair F).substitute → beaten (entries rs) x

variable (mode : Reading) (y : Block.values (workBlock String))
def agrees (rs : Records) := robust (entries rs) (F).requested (y .choice)

theorem agrees_iff (h : Block.solved ⟨none,.prohibited⟩ BookReadings.sarbash
    (workBlock String) (workSource (job mode)) y) (rs : Records) :
    agrees y rs ↔ confirms rs := by
  have e := (work_read (job mode) _ _ y (valid mode) h).2.1
  have r : y .choice = some (pair F).substitute := by cases mode <;> exact e
  unfold agrees
  rw [r]
  exact robust_iff ..

def conflict (work money : Span) : Records :=
  [⟨work,BookReview.request F⟩,
   ⟨money,⟨.notice .creditor (.received (F).requested),(pair F).main⟩⟩]

theorem conflict_iff (work money : Span) :
    confirms (conflict work money) ↔ work.hi < money.lo := by
  let act : Entry (options F) := ⟨work,BookReview.picked F⟩
  let pay : Entry (options F) := ⟨money,⟨(pair F).main,(F).requested,.deadlineMissed,.creditorDemands,
    .afterDeadline (.inl rfl)⟩⟩
  have eq : entries (conflict work money) = [act,pay] := rfl
  unfold confirms
  rw [eq]
  simp [beaten,act,pay,BookReview.picked,BookElection.pair]
  have := money.ordered
  omega

end Obligations.Audit.BookSlot
