import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

open ForgivenessConsentConsistency (Outcome)
variable (objected intact : Bool)

def doc : Forgiveness.Release P :=
  let id := "прощение"
  let notice : Forgiveness.Notice P :=
    {sent := t a 1,delivery := .received (a.first+2),receivedAsStated := yes a,
     replyUntil := t a 4,checkedThrough := t a 6,
     objections := if objected then
       [⟨id,a.key.debtor,a.key.creditor,t a 3,.decided true (t a 3)⟩] else []}
  {id,main := a.key,formation := .byNotice notice,creditorAssented := yes a,
   otherwiseValid := yes a,thirdPartyRightsIntact := .decided intact (t a 0),
   donativeIntent := .decided false (t a 0),giftPermitted := .pending,
   coverage := .named [⟨a.key,.part ⟨a.rest,a.due⟩,none⟩]}

def atNotice (book : Book String P) (known : Moment) := do
  let r ← (doc a objected intact).apply book (t a 2) known
  return (r.status,r.effective,← r.book.remaining a.key (t a 2) known)

def replay := do
  let early ← (doc a objected intact).apply (base a) (t a 2) (t a 2)
  atNotice a objected intact early.book (t a 6)

def releaseAt : Assessment (Bool × Bool) Unit := ⟨(objected,intact),⟨2,0⟩,⟨6,0⟩,()⟩

def translate (o : Outcome) : Outcome :=
  (o.1,o.2.1.map (fun d => ⟨a.first+d.day,d.withinDay⟩),units a o.2.2)

def finalRelease : Outcome :=
  if objected then (.objected,none,a.due)
  else if intact then (.confirmed,some (t a 2),a.rest) else (.ineffective,none,a.due)

def releaseCheck :=
  atNotice a objected intact (base a) (t a 2) =
    .ok (if intact then (.presumed,some (t a 2),a.rest) else (.ineffective,none,a.due)) ∧
  atNotice a objected intact (base a) (t a 6) = .ok (finalRelease a objected intact) ∧
  replay a objected intact = .ok (finalRelease a objected intact)

def releaseLaw (balance : Nat) :=
  releaseCheck a objected intact ∧
  ∃ o, Witness ForgivenessConsentConsistency.model (releaseAt objected intact) o ∧
    replay a objected intact = .ok (translate a o) ∧
    atNotice a objected intact (base a) (t a 6) = .ok (translate a o) ∧
    balance = (translate a o).2.2 ∧ (balance < a.due ↔ objected = false ∧ intact = true)

theorem release_exact (balance : Nat) :
    releaseLaw a objected intact balance ↔
    releaseCheck a objected intact ∧ balance = (finalRelease a objected intact).2.2 := by
  constructor
  · rintro ⟨ok,o,_,late,_,eq,_⟩
    rw [Except.ok.inj (late.symm.trans ok.2.2)] at eq
    exact ⟨ok,eq⟩
  · rintro ⟨ok,rfl⟩
    obtain ⟨o,w⟩ := ForgivenessConsentConsistency.release_realizable
      (releaseAt objected intact) ⟨rfl,rfl⟩
    have same : translate a o = finalRelease a objected intact := by
      rw [w.1]
      cases objected <;> cases intact <;> rfl
    refine ⟨ok,o,w,?_⟩
    rw [same]
    refine ⟨ok.2.2,ok.2.1,rfl,?_⟩
    cases objected <;> cases intact <;> simp [finalRelease,a.smaller]

end Obligations.Audit.BookExit
