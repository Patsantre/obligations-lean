import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCertificate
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
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross

variable (earlier later : Moment) (ch : ClaimTransfer.Character) (who : Side) (i : Nat)

theorem next_unique {other : ClaimTransfer.Character} (d : Deed P) (x y : Step P) (p : proven earlier ch d x)
    (q : proven later other d y) : x.next = y.next := by
  cases d with
  | assign =>
    obtain ⟨_,_,_,_,_,rfl⟩ := p
    obtain ⟨_,_,_,_,_,rfl⟩ := q
    rfl
  | jointSale =>
    obtain ⟨_,_,_,rfl⟩ := p
    obtain ⟨_,_,_,rfl⟩ := q
    rfl
  | substitute =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := p
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := q
    rfl
  | assume a f stamp part =>
    obtain ⟨l,u,b,_,_,_,rfl⟩ := p
    obtain ⟨r,v,c,_,_,_,rfl⟩ := q
    have eq := DebtAssumption.Stability.mode_unique a f stamp earlier later l r u v b c
    rw [eq]
    rfl

theorem prefixAgreement (c e : Card P) (a b u v : Layout P) (ds : List (Deed P))
    (l : Valid c earlier ch a ds b) (r : Valid e later ch u ds v)
    (start : (a i).current = (u i).current) :
    (b i).current = (v i).current := by
  induction l generalizing u with
  | done => cases r; exact start
  | @step a b d ds s p _ _ ih =>
    cases r with
    | @step _ _ _ _ t q _ tail =>
      apply ih _ tail
      rw [write,write,(recorded _ _ _ _ p).2,(recorded _ _ _ _ q).2]
      by_cases k : inside (scope d) i
      · rw [if_pos k,if_pos k]
        exact next_unique _ _ _ _ _ _ p q
      rw [if_neg k,if_neg k]
      exact start

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
