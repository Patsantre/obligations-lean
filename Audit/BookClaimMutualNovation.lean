import Audit.BookClaimMutualTests
import Obligations.Novation
namespace Obligations.Audit.BookClaimMutualNovation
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

open Lean in
elab "novationImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.Novation 0 ++ `Obligations.Novation ++ id.getId
  return mkConst n

open Lean Elab Tactic in
elab "unfoldNovation " id:ident : tactic => do
  let n := Name.num `_private.Obligations.Novation 0 ++ `Obligations.Novation ++ id.getId
  liftMetaTactic1 fun g => Lean.Meta.unfoldTarget g n

abbrev finish := novationImpl% Deed.finish
abbrev inspect := novationImpl% Deed.checked
abbrev Key := Discharge.Target String String
abbrev Verified (a : Deed String) (cut known : Moment) :=
  {r : Novation.Result String // a.Certified cut known r}

def replaced (a : Deed String) (b out : Ledger) :=
  out.records = b.records ∧ out.proofs = b.proofs ∧ out.releases = b.releases ∧
    ∃ p : Pact, p.fromRelease = false ∧ p.id = a.id ∧ p.effective = a.signed ∧
      out.pacts = p :: b.pacts

theorem finishShape (a : Deed String) (b : Ledger) (cut known : Moment)
    (os : List (Novation.Old String)) (ks : List Key) (n : Novation.Replacement String)
    (ls : List (Discharge.Leg String String)) (ends : List (Key × Nat))
    (r : Verified a cut known) (h : finish a b cut known os ks n ls ends = .ok r) :
    replaced a b r.val.book := by
  unfold finish at h
  revert h
  unfoldNovation Deed.finish
  intro h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  split at h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  have eq := Except.ok.inj h
  subst r
  refine ⟨rfl,rfl,rfl,_,?_,?_,?_,rfl⟩ <;> rfl

theorem branch {α : Type} {p : Prop} [Decidable p] {x y : Calc α} {r : α}
    (h : (if p then x else y) = .ok r) : x = .ok r ∨ y = .ok r := by
  split at h
  · exact Or.inl h
  · exact Or.inr h

theorem rebuilt (a : Deed String) (b : Ledger) (cut known : Moment)
    (r : Verified a cut known) (h : inspect a b cut known = .ok r)
    (changed : r.val.status = .replaced) : replaced a b r.val.book := by
  unfold inspect at h
  revert h
  unfoldNovation Deed.checked
  intro h
  dsimp only at h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · have e := Except.ok.inj h; subst r; contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · have e := Except.ok.inj h; subst r; contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  cases e : a.intent <;> rw [e] at h <;> dsimp only at h
  all_goals try (have q := Except.ok.inj h; subst r; contradiction)
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · have e := Except.ok.inj h; subst r; contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · have e := Except.ok.inj h; subst r; contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · have e := Except.ok.inj h; subst r; contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  rcases branch h with h|h
  · contradiction
  obtain ⟨_,_,h⟩ := peel h
  exact finishShape _ _ _ _ _ _ _ _ _ _ h

theorem actual (a : Deed String) (b : Ledger) (cut known : Moment)
    (r : Novation.Result String) (h : a.apply b cut known = .ok r)
    (changed : r.status = .replaced) : replaced a b r.book := by
  change (inspect a b cut known).map Subtype.val = .ok r at h
  cases done : inspect a b cut known with
  | error e => rw [done] at h; contradiction
  | ok out =>
    rw [done] at h
    have eq : out.val = r := Except.ok.inj h
    subst r
    exact rebuilt _ _ _ _ out done changed

end Obligations.Audit.BookClaimMutualNovation
