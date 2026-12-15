import Audit.BookClaimMutualNovation
namespace Obligations.Audit.BookClaimMutualSecurity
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
open BookClaimReplayLoop (valid strip)
open BookClaimReplayArchive (initial retain noPacts)
open BookClaimMutual
open BookClaimMutualPair
open BookClaimMutualLoop
open BookClaimMutualSubmit
open BookClaimMutualTimeline
open BookClaimMutualOrder
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio (Reorder)
open BookClaimMutualTie
open BookClaimMutualReview
open Novation (Deed Security)
open BookClaimMutualNovation

theorem carry (a : Deed String) (b : Ledger) (cut known : Moment)
    (r : Novation.Result String) (run : a.apply b cut known = .ok r)
    (changed : r.status = .replaced) (absent : a.consents = []) :
    ∀ s ∈ r.carried, s.provider = a.debtor := by
  have exactList := (Novation.Deed.apply_certified a b cut known r run).2.2.2 changed
  intro s mem
  have yes := ((exactList s).mp mem).2
  apply Classical.byContradiction
  intro third
  rw [Novation.thirdPartyWithoutConsent a s known third absent] at yes
  cases yes

theorem retained (start : Ledger) (init : original start)
    (p : Pact) (present : p ∈ start.pacts)
    (t : Moment) (ds : List Doc) (last : Ledger)
    (path : Timeline start t ds last) : p ∈ last.pacts := by
  have same := congrArg Discharge.Book.pacts (summary _ _ _ _ init path).2
  change last.pacts.filter (keep last.releases) = start.pacts at same
  rw [← same] at present
  exact (List.mem_filter.mp present).1

def survives (a : Deed String) (r : Novation.Result String) :=
  (a.consents = [] → ∀ s ∈ r.carried, s.provider = a.debtor) ∧
  ∃ p : Pact, p.id = a.id ∧ p.effective = a.signed ∧ p.fromRelease = false ∧ p ∈ r.book.pacts ∧
    ∀ t ds last, Timeline r.book t ds last →
      p ∈ last.pacts ∧
      ∀ d next known, submit d (refresh r.book last next) next known =
        submit d {r.book.throughDate next with releases := ds} next known

theorem together (a : Deed String) (b : Ledger) (cut known : Moment)
    (init : original b) (r : Novation.Result String)
    (run : a.apply b cut known = .ok r) (changed : r.status = .replaced) :
    survives a r := by
  obtain ⟨_,_,fresh,p,tag,id,date,eq⟩ := actual a b cut known r run changed
  have start : original r.book := by
    refine ⟨?_,fresh.trans init.2⟩
    rw [eq]
    intro q h
    rcases List.mem_cons.mp h with rfl | m
    · exact tag
    · exact init.1 _ m
  have mem : p ∈ r.book.pacts := by rw [eq];exact List.mem_cons_self ..
  refine ⟨carry a b cut known r run changed,p,id,date,tag,mem,?_⟩
  intro t ds last path
  exact ⟨retained r.book start p mem t ds last path,direct _ _ _ _ start path⟩

theorem preservedExactly (start : Ledger) (init : original start) (t : Moment)
    (ds : List Doc) (last : Ledger) (path : Timeline start t ds last)
    (p : Pact) (notRelease : p.fromRelease = false) :
    p ∈ last.pacts ↔ p ∈ start.pacts := by
  have same := congrArg Discharge.Book.pacts (summary _ _ _ _ init path).2
  change last.pacts.filter (keep last.releases) = start.pacts at same
  rw [← same,List.mem_filter]
  simp [keep,notRelease]

theorem withoutConsent (a : Deed String) (b : Ledger) (cut known : Moment)
    (r : Novation.Result String) (run : a.apply b cut known = .ok r)
    (changed : r.status = .replaced) (absent : a.consents = []) (s : Security String) :
    s ∈ r.carried ↔ s ∈ a.securities.eraseDups ∧
      s.provider = a.debtor ∧ s.retainedByParties = true := by
  have exactList := (Novation.Deed.apply_certified a b cut known r run).2.2.2 changed
  constructor
  · intro h
    have provider := carry a b cut known r run changed absent s h
    obtain ⟨mem,ok⟩ := (exactList s).mp h
    refine ⟨mem,provider,?_⟩
    cases e : s.retainedByParties
    · simp [Novation.Deed.continues,e] at ok
      cases ok
    · rfl
  · rintro ⟨mem,provider,keep⟩
    apply (exactList s).mpr
    refine ⟨mem,?_⟩
    simp [Novation.Deed.continues,keep,provider]
    rfl

end Obligations.Audit.BookClaimMutualSecurity
