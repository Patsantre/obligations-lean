import Audit.BookOrderCompactRefundState
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Refunds
variable (rs : List Refund) (watch : Q → Entry J) (f : J → Amounts)

def agreesAt (q r : Q) :=
  (watch q).debt = (watch r).debt → ∀ i, seen watch q i → seen watch r i →
    carries rs (watch q).debt i (watch q).time (watch r).time →
    paid watch f q i → paid watch f r i

def minimum : State := fun d t i => ∃ q, (watch q).debt = d ∧
  carries rs d i (watch q).time t ∧ seen watch q i ∧ paid watch f q i

def maximum : State := fun d t i => ∀ r, (watch r).debt = d →
  carries rs d i t (watch r).time → seen watch r i → paid watch f r i

theorem minFlow : continues rs (minimum rs watch f) := by
  rintro d i s t k ⟨q,e,h,x⟩
  exact ⟨q,e,trans rs h k,x⟩

theorem maxFlow : continues rs (maximum rs watch f) := by
  intro d i s t k h r e g
  exact h r e (trans rs k g)

theorem boundsOf (a : State) (run : continues rs a) (ok : matchesState watch f a)
    (d : DebtId) (t : Moment) (i : Nat) :
    (minimum rs watch f d t i → a d t i) ∧ (a d t i → maximum rs watch f d t i) := by
  constructor
  · rintro ⟨q,rfl,k,m,p⟩
    exact run _ _ _ _ k ((ok q i m).mpr p)
  rintro h r e k m
  rw [← e] at h k
  exact (ok r i m).mp (run _ _ _ _ k h)

theorem extremes (h : ∀ q r, agreesAt rs watch f q r) :
    matchesState watch f (minimum rs watch f) ∧ matchesState watch f (maximum rs watch f) := by
  constructor
  · intro r i k
    constructor
    · rintro ⟨q,e,t,m,p⟩
      rw [← e] at t
      exact h q r e i m k t p
    exact fun p => ⟨r,rfl,refl ..,k,p⟩
  intro q i m
  exact ⟨fun p => p q rfl (refl ..) m,fun p r e t k => h q r e.symm i m k t p⟩

theorem flow_iff :
    (∃ a, continues rs a ∧ matchesState watch f a) ↔ ∀ q r, agreesAt rs watch f q r := by
  constructor
  · rintro ⟨a,inc,ok⟩ q r e i m n k p
    have x := inc _ _ _ _ k ((ok q i m).mpr p)
    rw [e] at x
    exact (ok r i n).mp x
  exact fun h => ⟨_,minFlow rs watch f,(extremes rs watch f h).1⟩

end Refunds
end History
end Obligations.Audit.FiniteConsistency
