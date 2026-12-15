import Audit.BookOrderCompactPostingFull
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

variable (r s : Setoff.Result P)

def line (m : Setoff.Match) : Adjustment :=
  let v := (toDate s m.declaration m.effective : Int) - toDate r m.declaration m.effective
  ⟨m.declaration,m.effective,v,v⟩

def distinctLines : List Adjustment → List Adjustment
  | [] => []
  | x :: xs =>
    if xs.any (fun y => x.id == y.id && x.cut == y.cut) then distinctLines xs
    else x :: distinctLines xs

theorem subsetLines (xs : List Adjustment) (x : Adjustment) (h : x ∈ distinctLines xs) :
    x ∈ xs := by
  induction xs with
  | nil => exact h
  | cons y ys ih =>
    rw [distinctLines] at h
    split at h
    · exact .tail _ (ih h)
    rcases List.mem_cons.mp h with rfl|e
    · exact .head _
    exact .tail _ (ih e)

theorem keepLine (xs : List Adjustment) (x : Adjustment) (h : x ∈ xs) :
    ∃ y ∈ distinctLines xs, y.id = x.id ∧ y.cut = x.cut := by
  induction xs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    rw [distinctLines]
    split
    · next e =>
        rcases List.mem_cons.mp h with rfl|m
        · simp at e
          obtain ⟨z,k,a,b⟩ := e
          obtain ⟨w,l,c,d⟩ := ih z k
          exact ⟨w,l,c.trans a.symm,d.trans b.symm⟩
        exact ih _ m
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨_,.head _,rfl,rfl⟩
    obtain ⟨w,l,c,d⟩ := ih _ m
    exact ⟨w,.tail _ l,c,d⟩

def report := distinctLines ((r.entries ++ s.entries).map (line r s))

theorem report_exact : accurate (report r s) r s ∧ covers (report r s) r.entries ∧
    covers (report r s) s.entries := by
  constructor
  · intro x h
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp (subsetLines _ _ h)
    exact ⟨rfl,rfl⟩
  have all (m : Setoff.Match) (h : m ∈ r.entries ++ s.entries) :=
    keepLine _ _ (List.mem_map_of_mem (line r s) h)
  exact ⟨fun m h => all m (List.mem_append_of_mem_left _ h),
    fun m h => all m (List.mem_append_of_mem_right _ h)⟩

def generate (a b : Snapshot P) : Except (Damages.Issue String) (List Adjustment) := do
  let x ← resultOf a
  let y ← resultOf b
  return report x y

theorem generate_exact (a b : Snapshot P) (xs : List Adjustment) :
    generate a b = .ok xs ↔ ∃ x y, resultOf a = .ok x ∧ resultOf b = .ok y ∧
      report x y = xs := by
  cases h : resultOf a <;> cases k : resultOf b <;>
    simp [generate,h,k,bind,Except.bind,pure,Except.pure]

end Posting
end History
end Obligations.Audit.FiniteConsistency
