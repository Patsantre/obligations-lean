import Audit.BookClaimReleaseGuard
namespace Obligations.Audit.BookClaimReplay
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

abbrev Pact := Discharge.Pact String String
abbrev Receipt := Forgiveness.Result String
abbrev Doc := Document String String
abbrev Calc := Except (Damages.Issue String)

def added (b : Ledger) (id : String) (cut : Moment) (o : Receipt) :=
  o.book = b.throughDate cut ∨
  ∃ p : Pact, p.fromRelease = true ∧ p.id = id ∧
    o.book = {b.throughDate cut with pacts := p :: b.pacts}

theorem peel {A B : Type} {x : Calc A} {f : A → Calc B} {r : B}
    (h : (x >>= f) = .ok r) : ∃ v, x = .ok v ∧ f v = .ok r := by
  cases x with
  | error _ => contradiction
  | ok v => exact ⟨v,rfl,h⟩

theorem posted (a : Release String) (b : Ledger) (cut known : Moment) (o : Receipt)
    (h : record a b cut known = .ok o) : added b a.id cut o := by
  unfold record at h
  revert h
  unfoldRelease Release.post
  intro h
  dsimp only at h
  obtain ⟨⟨c,t⟩,_,h⟩ := peel h
  cases t
  · exact .inl (congrArg Forgiveness.Result.book (Except.ok.inj h).symm)
  · dsimp only at h
    obtain ⟨_,_,h⟩ := peel h
    split at h <;> simp only [bind,Except.bind,pure,Except.pure] at h
    all_goals
      repeat' first | contradiction | split at h
      all_goals
        have eq := Except.ok.inj h
        subst o
        unfold added
        first | exact Or.inl rfl | (refine Or.inr ⟨_,?_,?_,rfl⟩ <;> rfl)

end Obligations.Audit.BookClaimReplay
