import Audit.BookDischargeCommon
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def advance (t : Change.Transfer P) :=
  match t.advance with
  | .definedClass f => f t.successor
  | _ => false

def endAt (t : Change.Transfer P) (d : Nat) :=
  t.effectiveOn ≤ d ∧ advance t = false ∧
  ∃ w, t.notice = some w ∧ w.last < d ∧
    ∀ x, t.expressConsent = some (t.successor,x) → w.last < x

theorem ended_iff (t : Change.Transfer P) (old : P) (d : Nat) :
    ((Succession.debtTransfer t).atDay old d).standing = .ended ↔ endAt t d := by
  by_cases e : d < t.effectiveOn
  · simp [Succession.atDay,e,endAt,Nat.not_le_of_lt e]
  have h := Nat.le_of_not_lt e
  simp only [Succession.atDay,e,if_false]
  change (if advance t || t.expressConsent.any (fun x =>
    x.1 = t.successor && x.2 ≤ d && !t.notice.any (fun w => w.last < x.2))
    then Standing.continues else if t.notice.any (fun w => w.last < d) then .ended else .awaitingConsent)
      = .ended ↔ _
  cases a : t.notice with
  | none => simp [endAt,a,Option.any]; split <;> simp
  | some w =>
    cases b : t.expressConsent with
    | none =>
      cases c : advance t <;> simp [endAt,a,b,h,c,Option.any]
    | some p =>
      obtain ⟨person,x⟩ := p
      cases c : advance t <;> by_cases q : person = t.successor <;>
        simp [endAt,a,b,h,c,q,Option.any] <;> split <;> simp_all <;> omega

theorem stays_ended (s : Succession P) (old : P) (d k : Nat) (h : d ≤ k)
    (ended : (s.atDay old d).standing = .ended) : (s.atDay old k).standing = .ended := by
  cases s with
  | none => contradiction
  | reorganization _ _ => contradiction
  | death atDay heir lives =>
    by_cases q : d < atDay
    · simp [Succession.atDay,q] at ended
    have r : ¬ k < atDay := by omega
    simpa [Succession.atDay,r] using (show (if lives then Standing.continues else .ended) = .ended by
      simpa [Succession.atDay,q] using ended)
  | debtTransfer t =>
    rw [ended_iff] at ended ⊢
    obtain ⟨e,a,w,b,c,z⟩ := ended
    exact ⟨by omega,a,w,b,by omega,z⟩

end Obligations.Audit.BookDischarge
