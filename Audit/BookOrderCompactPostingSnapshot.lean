import Audit.BookOrderCompactPostingShared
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

structure Snapshot (P : Type) where
  input : InputBook P
  records : List (Row P)
  spans : List (Span P)

variable (z : Snapshot P)
def resultOf := Setoff.evaluate z.input.book z.input.declarations z.input.seen

def compileSnapshot : Except (Damages.Issue String) (Bool × List Stamp) := do
  let r ← resultOf z
  let ok ← balances r z.spans
  let ss ← survey r (probesOf z.spans)
  return (decide (r.book.records = z.records) && ok, stampsFor (pairs r) ++ ss)

def explainsSnapshot (a : State) :=
  ∃ r, resultOf z = .ok r ∧ r.book.records = z.records ∧ recordedBoth (pairs r) a ∧
    ∀ s ∈ z.spans, accountsFor r a s

theorem snapshot_exact (a : State) :
    (∃ ss, compileSnapshot z = .ok (true,ss) ∧ confirmed a ss) ↔ explainsSnapshot z a := by
  cases h : resultOf z with
  | error e => simp [compileSnapshot,explainsSnapshot,h,bind,Except.bind]
  | ok r =>
    have split (ss : List Stamp) : confirmed a (stampsFor (pairs r) ++ ss) ↔
        recordedBoth (pairs r) a ∧ confirmed a ss := by
      rw [← stamps_exact]
      constructor
      · intro w
        exact ⟨fun s k => w s (List.mem_append_of_mem_left _ k),
          fun s k => w s (List.mem_append_of_mem_right _ k)⟩
      rintro ⟨u,v⟩ s k
      exact (splitMem _ _ k).elim (u s) (v s)
    cases b : balances r z.spans <;> cases u : survey r (probesOf z.spans) <;>
      simp [compileSnapshot,explainsSnapshot,h,bind,Except.bind,← balances_exact,
        ← survey_exact,b,u,pure,Except.pure]
    constructor
    · rintro ⟨_,⟨⟨e,k⟩,rfl⟩,w⟩
      exact ⟨e,((split _).mp w).1,((split _).mp w).2,k⟩
    rintro ⟨e,v,w,k⟩
    exact ⟨_,⟨⟨e,k⟩,rfl⟩,(split _).mpr ⟨v,w⟩⟩

end Posting
end History
end Obligations.Audit.FiniteConsistency
