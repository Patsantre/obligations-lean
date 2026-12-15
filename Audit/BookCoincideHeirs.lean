import Audit.BookCoincideSuccession
import Audit.SoleHeirIdentity
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

variable [DecidableEq P]

theorem creditor [DecidableEq I] (e : Death.Event P) (b : Death.Bond P)
    (book : Discharge.Book String P) (unit : I) (parts : List (Entitlement String P))
    (allocated : Bool) (rows : List (AllocatedPayment String P I)) (cut known : Moment)
    (perform : I → Nat → A) (xs : List (Obligation P A))
    (h : e.creditorClaims b book unit parts allocated rows cut known perform = .ok xs) :
    faithful xs := by
  simp only [Death.Event.creditorClaims,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at h
  repeat' first | split at h | contradiction
  · cases h; exact Or.inl rfl
  unfold Except.mapError at h
  split at h
  · contradiction
  rename_i result
  cases h
  exact succession _ _ _ _ _ _ result

def demand (payer holder : P) (n : Nat) : List (Obligation P Nat) :=
  if payer = holder ∨ n = 0 then [] else [⟨payer,holder,.perform n⟩]

theorem demand_exact (payer holder : P) (n : Nat) (q : Query P Nat) :
    exactRights (demand payer holder n) q ↔
    payer ≠ holder ∧ 0 < n ∧ q.claimant = holder ∧ q.respondent = payer ∧ q.content = .perform n := by
  by_cases same : payer = holder
  · simp [demand,same,exactRights]
  by_cases zero : n = 0
  · simp [demand,zero,exactRights]
  simp [exactRights,demand,same,zero,Obligation.MatchesClaim,Nat.pos_of_ne_zero zero]

theorem demand_safe (payer holder : P) (n : Nat) : faithful (demand payer holder n) := by
  rw [faith_iff,demand]
  split
  · simp [outward]
  next h => simp [outward,(not_or.mp h).1]

theorem sole (e : Death.Event P) (b : Death.Bond P)
    (book : Discharge.Book String P) (estate : Death.Estate P I) (cut known : Moment) (amount : Nat)
    (opened : SoleHeirIdentity.openingAmount e b book estate cut known = .ok amount) :
    SoleHeirIdentity.assess e b book estate cut known .ordinary = .ok ⟨0,amount,0⟩ ∧
    ∀ rule out, SoleHeirIdentity.assess e b book estate cut known rule = .ok out →
      demand b.key.creditor b.key.creditor out.remaining = [] ∧
      out.remaining + out.byIdentity = amount ∧ out.byPerformanceAfterOpening = 0 := by
  refine ⟨SoleHeirIdentity.ordinary_after_opening _ _ _ _ _ _ _ opened,?_⟩
  intro rule out h
  simp only [SoleHeirIdentity.assess,opened,bind,Except.bind,Except.mapError] at h
  cases z : SoleHeirIdentity.onIdentity b.key amount rule with
  | error err => rw [z] at h; contradiction
  | ok v =>
    rw [z] at h
    cases h
    exact ⟨by simp [demand],SoleHeirIdentity.accounts_for_opening _ _ _ _ z⟩

end Obligations.Audit.BookCoincide
