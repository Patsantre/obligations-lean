import Audit.BookOrderCompactPostingIdentitySuccessionPathExchange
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

theorem insertAcross (x y : Deed P) (xs ys zs : List (Deed P))
    (p : Pick x xs ys) (q : Pick y ys zs) :
    ∃ rest, Pick y xs rest ∧ Pick x rest zs := by
  induction p generalizing zs with
  | here => exact ⟨_,.later x q,.here _⟩
  | later d p ih =>
    cases q with
    | here => exact ⟨_,.here _,p⟩
    | later _ q =>
      obtain ⟨_,a,b⟩ := ih _ q
      exact ⟨_,.later _ a,.later _ b⟩

theorem removeFrom (x : Deed P) (xs ys zs : List (Deed P))
    (p : Pick x xs ys) (k : Arrangement xs zs) :
    ∃ rest, Pick x zs rest ∧ Arrangement ys rest := by
  induction p generalizing zs with
  | here => cases k with | next a b => exact ⟨_,a,b⟩
  | later d _ ih =>
    cases k with
    | next m n =>
      obtain ⟨_,a,b⟩ := ih _ n
      obtain ⟨_,u,v⟩ := insertAcross _ _ _ _ _ m a
      exact ⟨_,u,.next v b⟩

theorem compose (xs ys zs : List (Deed P)) (p : Arrangement xs ys) (k : Arrangement ys zs) :
    Arrangement xs zs := by
  induction p generalizing zs with
  | empty => exact k
  | next m _ ih =>
    obtain ⟨_,u,v⟩ := removeFrom _ _ _ _ m k
    exact .next u (ih _ v)

variable (c : Card P) (seen : Moment) (ch : ClaimTransfer.Character)
theorem rearrange (xs ys : List (Deed P)) (p : Arrangement ys xs)
    (a b : Layout P) (v : Valid c seen ch a xs b) (h : ordered ys) :
    Valid c seen ch a ys b := by
  induction p generalizing a with
  | empty => exact v
  | @next x ys xs zs m k ih =>
    have u := front _ _ _ _ _ _ m _ _ v (fun d j => h.1 _ ((sameMembers _ _ k d).mpr j))
    cases u with
    | step proof enabled rest => exact .step proof enabled (ih _ rest h.2)


theorem canonical (xs : List (Deed P)) (a b : Layout P) :
    replay c seen ch a (sort xs) = .ok b ↔
      ∃ ys, Arrangement ys xs ∧ Valid c seen ch a ys b := by
  rw [replay_exact]
  constructor
  · intro h
    exact ⟨_,reverseOrder _ _ (permutation _),h⟩
  rintro ⟨ys,p,v⟩
  have both : Arrangement (sort xs) ys :=
    compose _ _ _ (reverseOrder _ _ (permutation xs)) (reverseOrder _ _ p)
  exact rearrange _ _ _ _ _ both _ _ v (ordered_sort _)

theorem oneOutcome (xs ys : List (Deed P)) (p : Arrangement ys xs) (a b w : Layout P)
    (u : Valid c seen ch a xs b) (v : Valid c seen ch a ys w) : b = w := by
  have k := (canonical c seen ch xs a w).mpr ⟨ys,p,v⟩
  have h := (canonical c seen ch xs a b).mpr ⟨xs,compose _ _ _ (permutation xs)
    (reverseOrder _ _ (permutation xs)),u⟩
  exact Except.ok.inj (h.symm.trans k)

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
