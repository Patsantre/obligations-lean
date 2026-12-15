import Audit.BookClaimReplayTests
namespace Obligations.Audit.BookClaimMutual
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

theorem inactiveStatus (a : Release String) (date : Moment) (vote : ClaimTransfer.Statutory.Evidence)
    (signed : a.formation = .signed date vote) (unconditional : a.conditionalOnPayment = none) (b : Ledger) (cut known : Moment)
    (h : evaluate a b cut known = .ok (.confirmed,none)) : False := by
  unfold evaluate at h
  revert h
  unfoldRelease Release.activation
  intro h
  simp only [signed,unconditional,bind,Except.bind,pure,Except.pure] at h
  repeat' first | contradiction | split at h
  all_goals cases h

theorem active (a : Release String) (date : Moment) (vote : ClaimTransfer.Statutory.Evidence)
    (signed : a.formation = .signed date vote) (unconditional : a.conditionalOnPayment = none) (b : Ledger) (cut known : Moment) (o : Receipt)
    (h : record a b cut known = .ok o) (ok : o.status = .confirmed) :
    ∃ p : Pact, p.fromRelease = true ∧ p.id = a.id ∧
      o.book = {b.throughDate cut with pacts := p :: b.pacts} := by
  unfold record at h
  revert h
  unfoldRelease Release.post
  intro h
  dsimp only at h
  obtain ⟨⟨c,t⟩,activation,h⟩ := peel h
  cases t
  · have e : c = o.status := congrArg Forgiveness.Result.status (Except.ok.inj h)
    rw [e,ok] at activation
    exact False.elim (inactiveStatus a date vote signed unconditional b cut known activation)
  · dsimp only at h
    obtain ⟨_,_,h⟩ := peel h
    split at h <;> simp only [bind,Except.bind,pure,Except.pure] at h
    all_goals
      repeat' first | contradiction | split at h
      all_goals
        have eq := Except.ok.inj h
        subst o
        first | contradiction | (refine ⟨_,?_,?_,rfl⟩ <;> rfl)

end Obligations.Audit.BookClaimMutual
