import Audit.CourtInterestSettlement
import Audit.PaymentPriorityReadings
namespace Obligations.Audit.BookQueue
open PaymentComponents CourtInterestSettlement

def residual (s : AmountsDue) (paid : Nat) (r : AmountsDue) : Prop :=
  r.interest ≤ s.interest ∧ r.penalty ≤ s.penalty ∧ r.damages ≤ s.damages ∧
  r.total = s.total - paid

def uniqueBalance (s : AmountsDue) (paid : Nat) :=
  ∃ r, residual s paid r ∧ ∀ t, residual s paid t → t = r

def settledBySource (s : AmountsDue) (paid : Nat) :=
  paid = 0 ∨ s.total ≤ paid ∨
    s.interest + s.penalty = 0 ∨ s.interest + s.damages = 0 ∨ s.penalty + s.damages = 0

theorem reconstruction (s credits : AmountsDue) :
    residual s credits.total (allocate s credits) := by
  refine ⟨?_,?_,?_,conservation ..⟩ <;> simp only [allocate] <;> omega

theorem exists_balance (s : AmountsDue) (paid : Nat) : ∃ r, residual s paid r := by
  have h := reconstruction s ⟨paid,0,0⟩
  exact ⟨_,h⟩

theorem from_receipts (s r : AmountsDue) (paid : Nat) (ok : residual s paid r) :
    ∃ c : AmountsDue, c.total = min paid s.total ∧ allocate s c = r := by
  refine ⟨⟨s.interest-r.interest,s.penalty-r.penalty,s.damages-r.damages⟩,?_,?_⟩
  · simp only [residual,AmountsDue.total] at ok ⊢
    omega
  cases r
  simp only [residual,allocate,AmountsDue.mk.injEq] at ok ⊢
  omega

theorem fixed_iff (s : AmountsDue) (paid : Nat) :
    uniqueBalance s paid ↔ settledBySource s paid := by
  constructor
  · rintro ⟨r,_,all⟩
    let left : AmountsDue :=
      ⟨s.interest-paid,s.penalty-(paid-s.interest),s.damages-(paid-(s.interest+s.penalty))⟩
    let right : AmountsDue :=
      ⟨s.interest-(paid-(s.damages+s.penalty)),s.penalty-(paid-s.damages),s.damages-paid⟩
    have eq := (all left (by simp only [residual,left,AmountsDue.total]; omega)).trans
      (all right (by simp only [residual,right,AmountsDue.total]; omega)).symm
    have i := congrArg AmountsDue.interest eq
    have d := congrArg AmountsDue.damages eq
    simp only [left,right,settledBySource,AmountsDue.total] at i d ⊢
    omega
  intro h
  obtain ⟨r,v⟩ := exists_balance s paid
  refine ⟨r,v,?_⟩
  intro t w
  cases r; cases t
  simp only [residual,settledBySource,AmountsDue.total,AmountsDue.mk.injEq] at h v w ⊢
  omega

end Obligations.Audit.BookQueue
