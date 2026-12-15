import Audit.BookCoherenceTransfer
namespace Obligations.Audit.BookFill
open Consistency ClaimTransfer Formality
open Surety (Moment ConsecutivePayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (d : Surety.Distribution) (m : Resale Id Party)
  (onDay : Nat) (cut : Moment) (g : DealFacts Id Party) (acct : Collection Id Party d)

theorem document_forced (deal : ResaleOK p d m onDay cut) (ok : TitleOK p d m cut g acct) :
    sameDocument p d m cut g := by
  obtain ⟨_,_,_,_,_,_,_,_,doc,state,found,hit,passed⟩ := ok.registration
  change document p d m cut g = .ok doc at found
  obtain ⟨why,rfl⟩ := form_shape g.form g.third.contract (titleFile p d m cut g) _ g.third.acquired cut found
  have eq := transfer_projection p d m onDay cut g acct deal ok why state hit passed
  unfold sameDocument
  rw [found]
  unfold atMove
  simp only [Except.toOption,Option.bind_eq_bind,Option.bind,hit]
  exact congrArg some eq

end Obligations.Audit.BookFill
