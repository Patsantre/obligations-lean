import Audit.AccountFlow

namespace Obligations.Audit.FileFlow
open ClaimTransfer AccountFlow
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem bind_ok {α β : Type} (x : Except Issue α) (f : α → Except Issue β) (y : β) :
    (x >>= f) = .ok y ↔ ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp [bind,Except.bind]

theorem ok_bind {α β : Type} (x : α) (f : α → Except Issue β) :
    (Except.ok x >>= f) = f x := rfl

theorem err_bind {α β : Type} (x : Issue) (f : α → Except Issue β) :
    ((throw x : Except Issue α) >>= f) = Except.error x := rfl

set_option maxHeartbeats 1500000
variable (f : File K P I) (s : Account K P f.claim.quantity)

theorem holder (id : K) (t : Moment) (r : Payment P I) (k : Option Nat) (b)
    (ok : f.payHolder s id t r k = .ok b) : Paid s b := by
  simp only [ok_bind,err_bind,File.payHolder,pure,Except.pure,Except.ok.injEq] at ok
  split at ok
  · cases ok; exact same s
  split at ok
  · cases ok
    split
    · exact AccountFlow.trans (original s r.quantity k) (record _ _ _)
    exact original s r.quantity k
  split at ok
  · cases ok; exact collect s _ _ _
  split at ok
  · cases ok
    split <;> exact original s r.quantity k
  split at ok
  · rw [bind_ok] at ok
    obtain ⟨_,_,u⟩ := ok
    rw [bind_ok] at u
    obtain ⟨_,_,eq⟩ := u
    split at eq
    · cases eq; exact credit s r.quantity false
    cases eq; exact same s
  split at ok
  · obtain ⟨_,_,h⟩ := (bind_ok ..).mp ok
    split at h
    · cases h; exact same s
    split at h
    · obtain ⟨y,e,hy⟩ := (bind_ok ..).mp h
      split at hy
      · cases hy; exact named s _ _ _ e
      contradiction
    split at h
    · obtain ⟨y,e,eq⟩ := (bind_ok ..).mp h
      cases eq; exact named s _ _ _ e
    cases h; exact same s
  cases ok; exact same s

theorem pay (id : K) (t : Moment) (r : Payment P I) (k : Option Nat) (b)
    (ok : f.pay s id t r k = .ok b) : Paid s b := by
  simp only [ok_bind,err_bind,File.pay,pure,Except.pure,Except.ok.injEq] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  have h := ok
  split at h
  · obtain ⟨y,e,eq⟩ := (bind_ok ..).mp h
    cases eq; exact holder f s _ _ _ _ _ e
  have finish (m : Nat) (run : (do
      let a := if r.recipient = f.claim.creditor then s.credit m true
               else {s with otherUnapplied := s.otherUnapplied+m}
      return ← f.payHolder a id t {r with quantity := r.quantity-m}) = .ok b) : Paid s b := by
    obtain ⟨y,e,eq⟩ := (bind_ok ..).mp run
    cases eq
    refine AccountFlow.trans ?_ (holder f _ _ _ _ _ _ e)
    split
    · exact credit s m true
    exact same s
  split at h
  · exact finish _ h
  split at h
  · exact finish _ h
  split at h
  · exact finish _ h
  obtain ⟨_,_,u⟩ := (bind_ok ..).mp h
  split at u
  · exact finish _ u
  split at u
  · exact finish _ u
  contradiction

theorem post (row : Entry K (Posting K P I)) (b)
    (ok : f.post s row = .ok b) : Paid s b := by
  simp only [ok_bind,err_bind,File.post,pure,Except.pure,Except.ok.injEq] at ok
  split at ok
  · contradiction
  have h := ok
  split at h
  · exact protectedPayment f s _ _ _ _ h
  · exact third f s _ _ h
  · split at h
    · obtain ⟨_,e,eq⟩ := (bind_ok ..).mp h
      cases eq; exact agent s _ _ _ _ _ e
    split at h
    · contradiction
    have e := h
    split at e
    · split at e
      · contradiction
      cases e; exact forward s _ _ _ _ _
    contradiction
  · exact pay f s _ _ _ _ _ h
  · exact pay f s _ _ _ _ _ h

end Obligations.Audit.FileFlow
