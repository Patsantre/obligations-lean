import Audit.BookOrderCompactPostingIdentityCandidates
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

structure Prepared where
  reportRows : List Adjustment
  admissible : Bool
  prior : List Stamp
  revised : List Stamp

variable (old new : Snapshot P)
def prepare : Except (Damages.Issue String) Prepared := do
  let r ← resultOf old
  let s ← resultOf new
  let ps := overlapParts r s
  let x ← compileSnapshot (extend old ps)
  let y ← compileSnapshot (extend new ps)
  return ⟨report r s,!new.input.seen.before old.input.seen && x.1 && y.1,x.2,y.2⟩

def ready (z : Prepared) := ∃ r s i j, resultOf old = .ok r ∧ resultOf new = .ok s ∧
  z.reportRows = report r s ∧
  compileSnapshot (extend old (overlapParts r s)) = .ok (i,z.prior) ∧
  compileSnapshot (extend new (overlapParts r s)) = .ok (j,z.revised) ∧
  z.admissible = (!new.input.seen.before old.input.seen && i && j)

theorem prepare_exact (z : Prepared) : prepare old new = .ok z ↔ ready old new z := by
  constructor
  · intro h
    cases a : resultOf old with
    | error e => simp [prepare,a,bind,Except.bind] at h
    | ok r =>
      cases b : resultOf new with
      | error e => simp [prepare,a,b,bind,Except.bind] at h
      | ok s =>
        cases u : compileSnapshot (extend old (overlapParts r s)) with
        | error e => simp [prepare,a,b,u,bind,Except.bind] at h
        | ok x =>
          cases v : compileSnapshot (extend new (overlapParts r s)) with
          | error e => simp [prepare,a,b,u,v,bind,Except.bind] at h
          | ok y =>
            simp [prepare,a,b,u,v,bind,Except.bind,pure,Except.pure] at h
            subst z
            exact ⟨r,s,x.1,y.1,a,b,rfl,u,v,rfl⟩
  rintro ⟨r,s,i,j,a,b,w,u,v,k⟩
  simp only [prepare,a,b,bind,Except.bind,u,v,pure,Except.pure,← w,← k]

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
