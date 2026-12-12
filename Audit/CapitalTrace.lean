import Audit.CapitalPreparation
import Audit.ReturnExposure

namespace Obligations.Audit.CapitalTrace
open IndependentGuarantee Variation ReturnCapacity ReturnRegister CapitalCuts
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem mapped (xs : List (PaymentBasis K P)) :
    (xs.reverse.map PaymentBasis.line).reverse = xs.map PaymentBasis.line := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons,List.map_append,List.reverse_append,ih]

variable (f : File K P) (m : Recourse K P) (t : Moment) (own : Bool) (tr : RecoveryTrace K P)
theorem recorded (h : f.recoveryTrace m t own = .ok tr) :
    m.returnsThrough t = .ok tr.credits ∧
    creditedCapital tr.result.outlays.reverse tr.credits = .ok tr.returned := by
  unfold File.recoveryTrace at h
  obtain ⟨p,ready,hp⟩ := CapitalOrder.passed h
  have returned := (CapitalPreparation.prepared f m t own p ready).1
  unfold RecoveryPlan.finish at hp
  obtain ⟨n,ok,e⟩ := CapitalOrder.passed hp
  change Except.ok _ = _ at e
  cases e
  refine ⟨returned,?_⟩
  simp only [RecoveryTrace.result,mapped]
  exact ok

theorem reviewed (h : f.recoveryTrace m t own = .ok tr) :
    review tr.result.outlays tr.credits = true :=
  CapitalReview.accepted _ _ _ (recorded f m t own tr h).2

theorem totals (h : f.recoveryTrace m t own = .ok tr) :
    tr.result.repaid = sum Reimbursement.amount tr.credits ∧
    tr.result.repaid ≤ tr.result.regular + tr.result.byAgreement + tr.result.bySeparatePermission := by
  have b := bound (fun _ _ => true) (fun _ => true) (fun _ _ _ _ => rfl)
    _ _ _ (recorded f m t own tr h).2
  rw [rev] at b
  refine ⟨b.2,?_⟩
  rw [(TraceCover.allRows tr t).1]
  have e (ls : Lines K) : sum (value (fun _ _ => true)) ls = TraceCover.sum ls := by
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [sum,ih]; rfl
  rw [← e]
  change tr.returned ≤ _
  rw [b.2]
  exact b.1

open Consistency Composition

theorem joint (r : Recovery P K)
    (h : (if own then f.recovery m t else f.performanceRecovery m t) = .ok r) :
    m.returnsThrough t = .ok r.returns ∧
    r.repaid = sum Reimbursement.amount r.returns ∧
    r.repaid ≤ r.regular + r.byAgreement + r.bySeparatePermission ∧
    ∃ tr : RecoveryTrace K P, f.recoveryTrace m t own = .ok tr ∧ r = tr.result ∧
      ∃ posts, Legal r.outlays r.returns posts ∧
        (∀ b ∈ tr.payments, Witness GuaranteeCoverConsistency.model
          ⟨TraceCover.payment b,b.atTime,t,()⟩ (TraceCover.answer b)) ∧
        ∀ cut k after anyway, ∃ s, Witness GuaranteeLossConsistency.model
          (ReturnExposure.assessment tr posts t cut k after anyway) s := by
  have run : (f.recoveryTrace m t own).map RecoveryTrace.result = .ok r := by
    cases own <;> exact h
  cases eq : f.recoveryTrace m t own with
  | error err => rw [eq] at run; contradiction
  | ok x =>
    rw [eq] at run
    change Except.ok x.result = _ at run
    cases run
    have b := totals f m t own x eq
    exact ⟨(recorded f m t own x eq).1,b.1,b.2,x,rfl,rfl,
      (ReturnExposure.joint x t).mp (reviewed f m t own x eq)⟩

end Obligations.Audit.CapitalTrace
