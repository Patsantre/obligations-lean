import Audit.BookOrderRival
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority

variable (c : Case P) (v : BookFill.Review P) (out : Report P)

theorem exact_result : assess c v = .ok (some out) ↔ reconciled c v out := by
  constructor
  · intro h
    unfold assess at h
    cases a : (race c v).atTime c.facts.paidOn c.cut with
    | error _ => rw [a] at h; cases h
    | ok ord =>
      rw [a] at h
      cases b : exposure c v with
      | error _ => rw [b] at h; cases h
      | ok r =>
        rw [b] at h
        obtain _|r := r
        · cases h
        cases d : bookRisk c with
        | error _ => rw [d] at h; cases h
        | ok k =>
          rw [d] at h
          obtain _|k := k
          · cases h
          cases e : position c v with
          | error _ => rw [e] at h; cases h
          | ok x =>
            rw [e] at h
            obtain _|x := x
            · cases h
            simp only [bind,Except.bind,pure,Except.pure,verify,decide_eq_true_eq] at h
            split at h
            · rename_i ok
              obtain ⟨rfl,rfl,good⟩ := ok
              cases h
              exact ⟨a,b,d,x,e,by unfold agrees at good ⊢; exact of_decide_eq_true good,rfl⟩
            cases h
  rintro ⟨a,b,d,x,e,ok,eq⟩
  simp [assess,a,b,d,e,bind,Except.bind,pure,Except.pure,verify,ok,eq]

theorem unique_result {x y : Report P} (hx : reconciled c v x) (hy : reconciled c v y) : x = y :=
  Option.some.inj (Except.ok.inj (((exact_result c v x).mpr hx).symm.trans
    ((exact_result c v y).mpr hy)))

end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
