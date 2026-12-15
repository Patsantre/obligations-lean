import Audit.BookOrderCompactPostingLatest
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds

def covers (xs : List Adjustment) (ms : List Setoff.Match) :=
  ∀ m ∈ ms, ∃ x ∈ xs, x.id = m.declaration ∧ x.cut = m.effective

def includesDates (xs : List Adjustment) (ms : List Setoff.Match) :=
  ms.all fun m => xs.any fun x => x.id == m.declaration && x.cut == m.effective

theorem includes_exact (xs : List Adjustment) (ms : List Setoff.Match) :
    includesDates xs ms = true ↔ covers xs ms := by
  simp [includesDates,covers]

variable (id : String) (cut : Moment) (xs : List Adjustment)
def slice (r : Setoff.Result P) :=
  r.entries.filter (through id cut)

theorem slice_latest (r : Setoff.Result P) (h : covers xs r.entries) :
    slice id cut r = match latest id cut xs with
      | none => []
      | some x => slice x.id x.cut r := by
  have b := latest_best id cut xs
  cases e : latest id cut xs with
  | none =>
    rw [e] at b
    have skip (m : Setoff.Match) (a : m ∈ r.entries) : through id cut m = false := by
      obtain ⟨x,u,v,w⟩ := h m a
      have z := b x u
      simp [eligible,v,w] at z
      simpa [through] using z
    unfold slice
    generalize r.entries = ms at skip ⊢
    clear h
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.forall_mem_cons] at skip
      simp [skip.1,ih skip.2]
  | some x =>
    rw [e] at b
    obtain ⟨_,⟨same,le⟩,maximal⟩ := b
    have eq (m : Setoff.Match) (a : m ∈ r.entries) : through id cut m = through x.id x.cut m := by
      obtain ⟨y,u,v,w⟩ := h m a
      by_cases d : m.declaration = id
      · simp [through,same,d]
        have z := maximal y u
        simp [eligible,v,w,d] at z
        cases f : cut.before m.effective
        · rw [z f]
        simp [Surety.Moment.before] at *
        omega
      have ne : (m.declaration == id) = false := by simp [d]
      simp [through,same,ne]
    simp only [slice]
    generalize r.entries = ms at eq ⊢
    clear h
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      rw [List.forall_mem_cons] at eq
      simp only [List.filter_cons,eq.1,ih eq.2]

end Posting
end History
end Obligations.Audit.FiniteConsistency
