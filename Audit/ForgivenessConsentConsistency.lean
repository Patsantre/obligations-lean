import Obligations.Forgiveness
import Obligations.Consistency

namespace Obligations.Audit.ForgivenessConsentConsistency
open Discharge Forgiveness Consistency
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

private def t (d : Nat) : Moment := ⟨d,0⟩
private def key : Key Nat := ⟨"заём","возврат",1,2⟩
private def book : Book String Nat := {duties := [⟨{schedule :=
  ⟨⟨key.contract,key.duty,"срок",1,2,t 1⟩,t 0,3,[⟨t 1,3⟩],[],t 6⟩},true⟩]}
private def yes : Evidence := .decided true (t 0)
private def release (objected intact : Bool) : Release Nat :=
  let id := "прощение двух единиц"
  let notice : Notice Nat := {
    sent := t 1, delivery := .received 2, receivedAsStated := yes,
    replyUntil := t 4, checkedThrough := t 6, objections := if objected then
      [⟨id,1,2,t 3,.decided true (t 3)⟩] else []}
  {id,main := key, formation := .byNotice notice, coverage := .named [⟨key,.part ⟨1,3⟩,none⟩],
   creditorAssented := yes, otherwiseValid := yes, thirdPartyRightsIntact := .decided intact (t 0),
   donativeIntent := .decided false (t 0), giftPermitted := .pending}

private def observed (a : Release Nat) (base : Book String Nat) (known : Moment) := do
  let r ← a.apply base (t 2) known
  return (r.status,r.effective,← r.book.remaining key (t 2) known)

private def replay (a : Release Nat) := do
  let early ← a.apply book (t 2) (t 2)
  observed a early.book (t 6)

private def result (objection intact : Bool) : Status × Option Moment × Nat :=
  if objection then (.objected,none,3) else if intact then (.confirmed,some (t 2),1)
  else (.ineffective,none,3)

theorem reevaluation (objection intact : Bool) :
    observed (release objection intact) book (t 2) =
      .ok (if intact then (.presumed,some (t 2),1) else (.ineffective,none,3)) ∧
    observed (release objection intact) book (t 6) = .ok (result objection intact) ∧
    replay (release objection intact) = .ok (result objection intact) := by
  cases objection <;> cases intact <;> exact ⟨rfl,rfl,rfl⟩

inductive Route where | direct | replayed
abbrev Outcome := Status × Option Moment × Nat

def model : Model (Bool × Bool) Unit Route Unit (Except (Damages.Issue String) Outcome) Outcome where
  admissible a := a.cut = t 2 ∧ a.knownThrough = t 6
  possible a o := o = result a.history.1 a.history.2
  derives a route _ v := let doc := release a.history.1 a.history.2
    v = match route with | .direct => observed doc book (t 6) | .replayed => replay doc
  satisfies o _ v := v = .ok o
  gap _ _ := False

theorem release_realizable : JointlyRealizable model := by
  intro a _
  refine ⟨_,rfl,?_⟩
  intro route _ v law
  obtain ⟨_,direct,again⟩ := reevaluation a.history.1 a.history.2
  cases route with
  | direct => exact law.trans direct
  | replayed => exact law.trans again

end Obligations.Audit.ForgivenessConsentConsistency
