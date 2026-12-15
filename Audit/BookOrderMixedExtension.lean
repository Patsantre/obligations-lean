import Audit.BookOrderMixedEvents
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def base (x : Event) : Event := (x.1,x.2 / 2)
def extend (r : Relation) (x : Edge) : Bool :=
  if base x.1 = base x.2 then decide (x.1.2 < x.2.2) else r (base x.1,base x.2)

theorem extend_exact {r : Relation} (h : chronological r) :
    chronological (extend r) ∧ restrict (extend r) = r := by
  have self (x : Event) : base (original x) = x := by simp [base,original,Nat.mul_div_cancel_left]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x
    simp [extend]
  · intro x y ne
    by_cases eq : base x = base y
    · have diff : x.2 ≠ y.2 := fun e => ne (Prod.ext (show (base x).1 = (base y).1 from congrArg Prod.fst eq) e)
      simp only [extend,eq,if_true,decide_eq_true_eq]
      omega
    simpa only [extend,if_neg eq,if_neg (Ne.symm eq)] using h.1.total _ _ eq
  · intro x y z
    by_cases a : base x = base y
    · by_cases b : base y = base z
      · simp only [extend,a,b,if_true,decide_eq_true_eq]
        omega
      simp only [extend,a,if_true,if_neg b]
      exact fun _ e => e
    by_cases b : base y = base z
    · simp only [extend,← b,if_true,if_neg a]
      exact fun e _ => e
    simp only [extend,if_neg a,if_neg b]
    intro p q
    have e := h.1.trans _ _ _ p q
    have ne : base x ≠ base z := by
      intro eq
      rw [eq,h.1.irrefl] at e
      contradiction
    rw [if_neg ne]
    exact e
  · intro x before
    have diff : base x.1 ≠ base x.2 := by
      intro eq
      have same : x.1.1 = x.2.1 := show (base x.1).1 = (base x.2).1 from congrArg Prod.fst eq
      simp [same,Moment.before] at before
    simp only [extend,if_neg diff]
    exact h.2 _ before
  funext x
  obtain ⟨x,y⟩ := x
  simp only [restrict,Function.comp_apply,liftEdge,extend,self]
  split
  · rename_i eq
    subst y
    simp [h.1.irrefl]
  rfl

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
