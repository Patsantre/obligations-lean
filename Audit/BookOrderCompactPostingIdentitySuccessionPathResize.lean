import Audit.BookOrderCompactPostingIdentitySuccessionPathSeats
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

variable (seen cut : Moment) (ch : ClaimTransfer.Character)
def fits (n : Nat) (ds : List (Deed P)) := ∀ d ∈ ds, (scope d).hi ≤ n

theorem fitsCard (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) : fits c.face ds := by
  induction v with
  | done => exact fun _ m => by cases m
  | @step a _ d ds s p k _ ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|u
    · rw [← (recorded _ _ _ _ p).2]
      exact k.2.2.1
    exact ih x u

theorem resizeReplay (c : Card P) (a b : Layout P) (ds : List (Deed P))
    (v : Valid c seen ch a ds b) (n : Nat) (k : fits n ds) :
    Valid {c with face := n} seen ch a ds b := by
  induction v with
  | done => exact .done _
  | @step a b d ds s p u _ ih =>
    have insideNew : s.part.hi ≤ n := by
      rw [(recorded _ _ _ _ p).2]
      exact k _ (.head _)
    exact .step p ⟨u.1,u.2.1,insideNew,u.2.2.2⟩ (ih (fun x m => k x (.tail _ m)))

def resize (f : File P) (n : Nat) : File P := {f with source := {f.source with face := n}}

variable (f : File P) (n : Nat) (a : Layout P)
theorem resize_exact (h : possible cut seen f a) (b : Layout P) :
    possible cut seen (resize f n) b ↔ fits n (visible cut f) ∧ b = a := by
  have lift (k : fits n (visible cut f)) : possible cut seen (resize f n) a := by
    obtain ⟨g,ds,m,v⟩ := h
    exact ⟨g,ds,m,resizeReplay _ _ _ _ _ _ v n (fun d u => k d ((sameMembers _ _ m d).mp u))⟩
  constructor
  · intro w
    have k : fits n (visible cut f) := by
      obtain ⟨_,ds,m,v⟩ := w
      exact fun d u => fitsCard _ _ _ _ _ _ v d ((sameMembers _ _ m d).mpr u)
    exact ⟨k,uniqueLayout _ _ _ _ _ w (lift k)⟩
  rintro ⟨k,rfl⟩
  exact lift k

theorem newUnits (h : possible cut seen f a) (i : Nat) (fresh : f.source.face ≤ i) :
    a i = initial f.source i := by
  obtain ⟨_,ds,_,v⟩ := h
  apply untouched _ _ _ _ _ _ v
  intro d m x
  have := fitsCard _ _ _ _ _ _ v d m
  have := x.2
  omega

def acceptsFace := (visible cut f).all fun d => decide ((scope d).hi ≤ n)

theorem face_exact (h : possible cut seen f a) :
    acceptsFace cut f n = true ↔ run cut seen (chronological (resize f n)) = .ok a := by
  rw [recover,resize_exact _ _ _ _ _ h]
  simp [acceptsFace,List.all_eq_true,fits]

theorem revisedDemand (reg reg' : Register P) (z w : Snapshot P) (r t : Setoff.Result P)
    (q : Demand P) (file : reg (address q) = some (.sequence f))
    (file' : reg' (address q) = some (.sequence (resize f n)))
    (e : w.input.seen = z.input.seen) (ok : supports (normalize reg) z r q) :
    supports (normalize reg') w t q ↔
      (resize f n).source ∈ obligations w ∧ q.span.lo + q.span.size ≤ n ∧
      acceptsFace q.span.cut f n = true ∧ live t q = .ok q.span.size ∧
      ∀ d ∈ visible q.span.cut f, openAt t f.source.target d := by
  obtain ⟨time,_,target,size,_,_,⟨b,v,auth⟩,_⟩ := (normalized_exact _ _ _ _ _ file).mp ok
  rw [normalized_exact _ _ _ _ _ file',feasible,e,face_exact _ _ _ _ _ v,recover]
  constructor
  · rintro ⟨_,mem,_,_,bound,l,⟨c,k,_⟩,o⟩
    have eq := ((resize_exact _ _ _ _ _ v c).mp k).2
    subst c
    exact ⟨mem,bound,k,l,o⟩
  rintro ⟨mem,bound,k,l,o⟩
  exact ⟨time,mem,target,size,bound,l,⟨b,k,auth⟩,o⟩

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
