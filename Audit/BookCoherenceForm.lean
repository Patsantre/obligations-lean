import Audit.BookCoherenceSources
namespace Obligations.Audit.BookFill
open Consistency ClaimTransfer Formality
open Surety (Moment ConsecutivePayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (d : Surety.Distribution) (m : Resale Id Party)
  (onDay : Nat) (cut : Moment) (g : DealFacts Id Party) (acct : Collection Id Party d)

def revised (f : File Id Party Unit) (t : Moment) (why : Option FormBarrier) :=
  {f with completeThrough := t, proposal := {f.proposal with formBarrier := why}}

theorem form_shape (facts : FileFacts Id Party) (source : Id) (f doc : File Id Party Unit)
    (t known : Moment) (ok : facts.fileThrough source f t known = .ok doc) :
    ∃ why, doc = revised f t why := by
  simp only [FileFacts.fileThrough,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | split at ok | contradiction | cases ok
  all_goals first | exact ⟨_,rfl⟩ | exact ⟨f.proposal.formBarrier,rfl⟩

end Obligations.Audit.BookFill
