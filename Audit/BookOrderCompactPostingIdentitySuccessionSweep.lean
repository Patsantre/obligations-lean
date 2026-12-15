import Audit.BookOrderCompactPostingIdentitySuccessionFace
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
namespace IdentityCheck
namespace Succession
variable (reg : Register P) (z : Snapshot P) (r : Setoff.Result P) (q : Demand P)

def inspected (s : Span P) :=
  ∃ m, reg (address q) = some m ∧ ∃ v, derived q.span.cut z.input.seen m v ∧
    s = whole v.source q.span.cut ∧ covered r v (cells s s.size)

def sweep : Except Issue (Span P × Bool) := do
  let some m := reg (address q) | .error (.missing (address q))
  let v ← compute q.span.cut z.input.seen m
  let s := whole v.source q.span.cut
  let b ← scan r v (cells s s.size)
  return (s,b)

theorem sweep_exact (s : Span P) :
    sweep reg z r q = .ok (s,true) ↔ inspected reg z r q s := by
  simp only [inspected,← compute_exact,← scan_exact]
  cases e : reg (address q) with
  | none => simp [sweep,e]
  | some m =>
    cases h : compute q.span.cut z.input.seen m with
    | error err => simp [sweep,e,h,bind,Except.bind]
    | ok v =>
      let w := whole v.source q.span.cut
      simp only [sweep,e,h,bind,Except.bind,Option.some.injEq,Except.ok.injEq,exists_eq_left']
      cases k : scan r v (cells w w.size) with
      | error err =>
        constructor
        · intro a; contradiction
        rintro ⟨rfl,a⟩
        rw [k] at a
        contradiction
      | ok b =>
        constructor
        · intro a
          cases a
          exact ⟨rfl,k⟩
        rintro ⟨rfl,a⟩
        rw [k] at a
        cases a
        rfl

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
