import Audit.BookOrderCompactPostingIdentitySuccessionSource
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

variable (cut seen : Moment)
def derived (m : Material P) (v : Frame P) :=
  seen.before cut = false ∧
  match m with
  | .sequence f => ∃ a, Path.explains cut seen f a ∧ v = byPath f a
  | .debtor a facts face => ∃ d, a.decide facts cut seen = .ok d ∧ v = byAgreement a face d
  | .creditor c => ∃ state g duty, c.chain.atTime cut = .ok state ∧
      c.snapshot cut = .ok (g,duty) ∧ fits (shares c g state) ∧ v = byAssignment (shares c g state)

theorem compute_exact (m : Material P) (v : Frame P) :
    compute cut seen m = .ok v ↔ derived cut seen m v := by
  cases h : seen.before cut with
  | true => simp [compute,h,derived,throw,throwThe,MonadExceptOf.throw,bind,Except.bind]
  | false =>
    cases m with
    | sequence f =>
      cases h' : Path.run cut seen f <;>
        simp [derived,h,compute,← Path.run_exact,h',Except.mapError,Except.map,bind,Except.bind,
          pure,Except.pure,eq_comm]
    | debtor a facts face =>
      cases e : a.decide facts cut seen <;>
        simp [derived,h,compute,e,Except.mapError,bind,Except.bind,pure,Except.pure,eq_comm]
    | creditor c =>
      cases a : c.chain.atTime cut with
      | error e => simp [derived,h,compute,a,Except.mapError,bind,Except.bind,pure,Except.pure]
      | ok state =>
        cases b : c.snapshot cut with
        | error e => simp [derived,h,compute,a,b,Except.mapError,bind,Except.bind,pure,Except.pure]
        | ok pair =>
          obtain ⟨g,duty⟩ := pair
          by_cases k : fits (shares c g state) <;>
            simp [derived,h,compute,a,b,k,Except.mapError,bind,Except.bind,pure,Except.pure,
              throw,MonadExceptOf.throw,eq_comm]

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
