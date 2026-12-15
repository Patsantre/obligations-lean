import Audit.BookClaimReplayOne
namespace Obligations.Audit.BookClaimReplayAgain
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
open BookClaimReplayOne

theorem second (a next : Release String) (b : Ledger) (cut known later : Moment) (o : Receipt)
    (fresh : b.releases = []) (free : b.pacts = [])
    (run : a.apply b cut known = .ok o) :
    next.apply o.book cut later =
      next.apply {b.throughDate cut with releases := [.single a]} cut later := by
  rw [clean o.book,restored b a cut known o fresh free run]

theorem repeatOne (a : Release String) (b : Ledger) (cut known : Moment)
    (fresh : b.releases = []) (free : b.pacts = []) :
    a.apply {b with releases := [.single a]} cut known = a.apply b cut known := by
  rcases b with ⟨duties,records,proofs,pacts,docs⟩
  change docs = [] at fresh
  change pacts = [] at free
  subst docs pacts
  have dedup : [Document.single a,Document.single a].eraseDups = [Document.single a] := by
    simp [List.eraseDups,List.eraseDups.loop]
  unfold Release.apply
  unfoldRelease Document.apply
  simp only [List.any_cons,List.any_nil,beq_self_eq_true,bne_self_eq_false,Bool.and_false,
    Bool.or_false,dedup,List.filter_nil,List.map_nil]
  rfl

theorem again (a : Release String) (b : Ledger) (cut known later : Moment) (o : Receipt)
    (fresh : b.releases = []) (free : b.pacts = [])
    (run : a.apply b cut known = .ok o) :
    a.apply o.book cut later = a.apply (b.throughDate cut) cut later := by
  rw [second a a b cut known later o fresh free run]
  exact repeatOne _ _ _ _ fresh free

theorem consistent (v : View) (o : Result) (p : possible v o)
    (a next : Release String) (known later : Moment) (early : Receipt)
    (run : a.apply o.2.book (day 20) known = .ok early) :
    a.apply early.book (day 20) later = a.apply o.2.book (day 20) later ∧
    next.apply early.book (day 20) later =
      next.apply {o.2.book with releases := [.single a]} (day 20) later := by
  obtain ⟨_,fresh,free,slice⟩ := BookClaimRelease.history v o p
  rw [again a _ _ known later early fresh free run,
    second a next _ _ known later early fresh free run,slice]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookClaimReplayAgain
