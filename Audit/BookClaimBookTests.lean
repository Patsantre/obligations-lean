import Audit.BookClaimBookCheck
namespace Obligations.Audit.BookClaimBookTests
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open BookClaimBook BookClaimBookCheck BookClaimBookParts
open BookClaimSetoffJoint

theorem full (s : Timing) (law pact : Option Bool) (a : Reading) :
    agreement 1 29 s law pact a := by
  match law,pact with
  | none,none => cases s <;> cases a <;> rfl
  | some x,none => cases x <;> cases s <;> cases a <;> rfl
  | none,some y => cases y <;> cases s <;> cases a <;> rfl
  | some x,some y => cases x <;> cases y <;> cases s <;> cases a <;> rfl

theorem missing :
    post (file 1 29 .basis none (some false)) .inclusive322 =
      .error (.history (.factNeeded "n")) := by rfl

theorem joint (s : Timing) (law pact : Option Bool) (a : Reading) (used : Nat) (done : Bool) :
    (readBack 1 29 s law pact a = some (used,true) ∧
      (done = true ↔ 1-used = 0)) ↔
    ∃ q, outcome s law pact a edge q used done :=
  reconcile edge s _ _ a (full s law pact a) used done

theorem witness105 :
    (∀ t : Trial data, t.ys = [late t.k t.z] ∧
      ∀ used ≤ t.k, partition t.k t.z used ∧ t.last.acquired-used = 30*t.k-t.z-used) ∧
    (∀ k z s law pact a out, post (file k z s law pact) a = .ok out →
      BookStrict.lawful (file k z s law pact) out) ∧
    (∀ s law pact a used done,
      (readBack 1 29 s law pact a = some (used,true) ∧
        (done = true ↔ 1-used = 0)) ↔
      ∃ q, outcome s law pact a edge q used done) :=
  ⟨fun t => ⟨exactLine t,safe t⟩,preserved,joint⟩

end Obligations.Audit.BookClaimBookTests
