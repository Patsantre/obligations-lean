import Audit.BookClaimMutual
namespace Obligations.Audit.BookClaimMutualPair
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue
open BookClaimReplayDates
open BookClaimReplayLoop
open BookClaimReplayArchive
open BookClaimMutual

abbrev pair := releaseImpl% postMutual

def paired (id : String) (a z : Release String) (b : Ledger) (cut known : Moment) (o : Receipt) :=
  o.book = b.throughDate cut ∨
  ∃ l r : Receipt, ∃ x y : Pact,
    record {a with id} b cut known = .ok l ∧ record {z with id} b cut known = .ok r ∧
    l.status = .confirmed ∧ r.status = .confirmed ∧
    l.book = {b.throughDate cut with pacts := x :: b.pacts} ∧
    r.book = {b.throughDate cut with pacts := y :: b.pacts} ∧
    x.fromRelease = true ∧ y.fromRelease = true ∧
    x.id = id ∧ y.id = id ∧ o.status = .confirmed ∧
    o.book = {b.throughDate cut with pacts := {x with id,legs := x.legs ++ y.legs} :: b.pacts}

theorem both (id : String) (a z : Release String) (b : Ledger) (cut known : Moment) (o : Receipt)
    (done : pair id a z b cut known = .ok o) : paired id a z b cut known o := by
  unfold pair at done
  revert done
  unfoldRelease postMutual
  intro done
  split at done
  case h_2 => contradiction
  rename_i date vote signed
  split at done
  case h_2 => contradiction
  rename_i other vote' signed'
  dsimp only at done
  split at done
  case inl => contradiction
  rename_i scope
  obtain ⟨_,_,done⟩ := peel done
  obtain ⟨l,left,done⟩ := peel done
  obtain ⟨r,right,done⟩ := peel done
  split at done
  · exact Or.inl (congrArg Forgiveness.Result.book (Except.ok.inj done).symm)
  obtain ⟨_,_,done⟩ := peel done
  split at done
  · exact Or.inl (congrArg Forgiveness.Result.book (Except.ok.inj done).symm)
  obtain ⟨_,_,done⟩ := peel done
  split at done
  · exact Or.inl (congrArg Forgiveness.Result.book (Except.ok.inj done).symm)
  obtain ⟨_,_,done⟩ := peel done
  split at done
  · contradiction
  rename_i confirmed
  simp at confirmed scope
  have absent {α : Type} (u : Option α) (h : u.isNone = true) : u = none := by
    cases u <;> first | rfl | contradiction
  obtain ⟨x,tx,ix,lx⟩ := active {a with id} date vote signed (absent _ scope.1.2) b cut known l left confirmed.1
  obtain ⟨y,ty,iy,ry⟩ := active {z with id} other vote' signed' (absent _ scope.2) b cut known r right confirmed.2
  rw [lx,ry] at done
  simp only [bind,Except.bind,pure,Except.pure] at done
  repeat' first | contradiction | split at done
  have eq := Except.ok.inj done
  subst o
  exact Or.inr ⟨l,r,x,y,left,right,confirmed.1,confirmed.2,lx,ry,tx,ty,ix,iy,rfl,rfl⟩

theorem postedDoc (d : Doc) (b : Ledger) (cut known : Moment) (o : Receipt)
    (done : single d b cut known = .ok o) : added b d.id cut o := by
  cases d with
  | single a => exact posted a b cut known o done
  | «mutual» id a z =>
    rcases both id a z b cut known o done with no | ⟨_,_,x,y,_,_,_,_,_,_,tag,_,_,_,_,eq⟩
    · exact Or.inl no
    · exact Or.inr ⟨{x with id,legs := x.legs ++ y.legs},tag,rfl,eq⟩

theorem localNames (id left right : String) (a z : Release String) (b : Ledger) (cut known : Moment) :
    pair id {a with id := left} {z with id := right} b cut known =
      pair id a z b cut known := by
  unfold pair
  unfoldRelease postMutual
  rfl

end Obligations.Audit.BookClaimMutualPair
