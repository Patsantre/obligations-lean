import Audit.BookClaimPolicyCompletion
namespace Obligations.Audit.BookClaimRelease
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

theorem original (k z : Nat) (s : Timing) (law pact : Option Bool)
    (pos : 0 < k) (le : z ≤ 29*k) : outcome (ledger k z s law pact) k z 0 := by
  obtain ⟨_,_,_,a,b,c,d⟩ := BookClaimHistoryBalance.complete k z s law pact pos le
  exact ⟨BookClaimCreditsParts.exactCredits k z s law pact pos le,
    BookClaimCreditsFull.dates k z s law pact pos le,a,b,c,d,
    BookClaimHistoryCounter.counter k z s law pact pos le⟩

theorem actual (k z : Nat) (s : Timing) (law pact : Option Bool) (a : Reading)
    (pos : 0 < k) (le : z ≤ 29*k) (ready : banned s law pact a ∨ ¬ unresolved law pact) (out : Setoff.Result String)
    (run : post (file k z s law pact) a = .ok out) :
    outcome out.book k z (out.applied "n") ∧ out.book.releases = [] ∧ out.book.pacts = [] ∧ out.book.throughDate (day 20) = out.book := by
  by_cases h : banned s law pact a
  · have eq : post (file k z s law pact) a = .ok (file k z s law pact).prior := by
      by_cases bar : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity
      · exact BookClaimBookDates.unchanged k z law pact s a bar
      have veto : law = some true ∨ pact = some true :=
        h.elim (fun b => False.elim (bar (.inl b))) (fun c => c.resolve_left (fun d => bar (.inr d)))
      rw [BookClaimPolicyTests.execute k z s law pact pos a bar,
        BookClaimPolicyRun.vetoed k z k s law pact pos (by rw [BookProhibit.veto,if_pos veto])]
      rfl
    rw [Except.ok.inj (run.symm.trans eq)]
    exact ⟨original k z s law pact pos le,rfl,rfl,rfl⟩
  have known := ready.resolve_left h
  have resolve : ∀ x : Option Bool, x ≠ some true → x ≠ none → x = some false := by
    rintro (_|(_|_)) <;> simp
  have x := resolve law (fun b => h (.inr (.inr (.inl b)))) (fun b => known (.inl b))
  have y := resolve pact (fun b => h (.inr (.inr (.inr b)))) (fun b => known (.inr b))
  subst law pact
  have eq := BookClaimSelectionPost.run k z k s pos le pos (Nat.le_refl _) a ⟨h,known⟩
  rw [Except.ok.inj (run.symm.trans eq)]
  change outcome _ k z (0+k) ∧ _
  rw [Nat.zero_add]
  exact ⟨BookClaimConcurrentJoint.joint k z k s _ _ pos le (Nat.le_refl _),rfl,rfl,rfl⟩

theorem history (v : View) (o : Result) (p : possible v o) :
    outcome o.2.book o.1.k o.1.z (o.2.applied "n") ∧
      o.2.book.releases = [] ∧ o.2.book.pacts = [] ∧ o.2.book.throughDate (day 20) = o.2.book := by
  have r := (BookClaimPolicyModel.facts v o p).1
  have pos := o.1.pos
  have le := (BookClaimSetoffCase.balances o.1).2.2.2
  rw [p.1,p.2.1] at le ⊢
  rw [p.1] at pos
  exact actual _ _ _ _ _ _ pos (by omega) r _ p.2.2.1

theorem allBooks (v : View) (o : Result) (p : possible v o) :
    outcome o.2.book o.1.k o.1.z (o.2.applied "n") ∧
      o.2.book.releases = [] ∧ o.2.book.pacts = [] := by
  obtain ⟨h,x,y,_⟩ := history v o p
  exact ⟨h,x,y⟩

end Obligations.Audit.BookClaimRelease
