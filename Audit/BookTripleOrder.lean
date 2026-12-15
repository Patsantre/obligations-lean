import Audit.BookRemedyTests
import Audit.CourtInterestSettlement
namespace Obligations.Audit.BookTriple
open CourtInterestSettlement

def add (a b : AmountsDue) : AmountsDue :=
  ⟨a.interest+b.interest,a.penalty+b.penalty,a.damages+b.damages⟩

theorem interest (d p : AmountsDue) :
    (allocate d p).interest = min (d.interest-p.interest) (d.total-p.total) := by
  simp only [allocate,AmountsDue.total]
  omega

theorem penalty (d p : AmountsDue) :
    (allocate d p).penalty = min (d.penalty-p.penalty) (d.total-p.total-(allocate d p).interest) := by
  simp only [allocate,AmountsDue.total]
  omega

theorem sum (a b : AmountsDue) : (add a b).total = a.total+b.total := by
  simp only [AmountsDue.total,add]; omega

theorem first (d p q : AmountsDue) :
    (allocate (allocate d p) q).interest = (allocate d (add p q)).interest := by
  rw [interest,interest,interest,conservation,sum]
  have z : q.interest ≤ q.total := by unfold AmountsDue.total; omega
  simp only [add]
  omega

theorem second (d p q : AmountsDue) :
    (allocate (allocate d p) q).penalty = (allocate d (add p q)).penalty := by
  rw [penalty,penalty,penalty,first,conservation,sum,interest,interest,sum]
  have z : q.interest+q.penalty ≤ q.total := by unfold AmountsDue.total; omega
  simp only [add]
  omega

end Obligations.Audit.BookTriple
