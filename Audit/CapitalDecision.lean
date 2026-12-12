import Audit.CapitalLedger

namespace Obligations.Audit.CapitalDecision
open IndependentGuarantee Variation CapitalSweep CapitalOrder CapitalPreparation
open ReturnCapacity ReturnRegister CapitalLedger
variable {K P : Type}

def Descending (t : Moment) : List Moment → Prop
  | [] => True
  | x :: xs => t.before x = false ∧ (∀ y ∈ xs, y.before x = true) ∧ Descending t xs

theorem flipOrder (t : Moment) (xs : List (Outlay K P)) (h : Sequence t xs)
    (acc : List Moment) (v : Descending t acc)
    (earlier : ∀ x ∈ xs, ∀ y ∈ acc, y.before x.atTime = true) :
    Descending t ((xs.map Outlay.atTime).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => exact v
  | cons x xs ih =>
    rw [List.map,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih h.2.2 _ ⟨h.1,earlier _ (.head _),v⟩ ?_
    intro z m y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.2.1 z m
    exact earlier z (.tail _ m) y hy

theorem newest (t : Moment) (bs : List (PaymentBasis K P)) (h : Descending t (times bs)) :
    Newest (bs.map PaymentBasis.line) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨?_,ih h.2.2⟩
    intro l m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    have e : a.atTime.before b.atTime = true :=
      h.2.1 _ (List.mem_map.mpr ⟨a,ma,rfl⟩)
    change b.atTime.before a.atTime = false
    simp [Surety.Moment.before] at e ⊢
    omega

/-- Предполагаемый результат с полной суммой возвратов. Использовать
как результат дела можно после проверки существования распределения. -/
def candidate (p : RecoveryPlan K P) : RecoveryTrace K P :=
  ⟨p.state,p.payments.reverse,sum Reimbursement.amount p.credits,p.credits,p.liability⟩

variable [DecidableEq K] [DecidableEq P]
variable (f : File K P) (m : Recourse K P) (t : Moment) (own : Bool) (p : RecoveryPlan K P)

theorem order (h : f.prepareRecovery m t own = .ok p) : Descending t (times p.payments) := by
  obtain ⟨xs,ok,eq⟩ := (prepared f m t own p h).2
  rw [eq]
  simpa using flipOrder t xs (sorted f p.state m t xs ok) [] trivial (by simp)

theorem ready (h : f.prepareRecovery m t own = .ok p) :
    Newest (candidate p).result.outlays.reverse := by
  simp only [candidate,RecoveryTrace.result,CapitalTrace.mapped]
  exact newest t _ (order f m t own p h)

theorem run (h : f.prepareRecovery m t own = .ok p) :
    f.recoveryTrace m t own =
      if review (candidate p).result.outlays p.credits then .ok (candidate p)
      else .error .repaymentAllocation := by
  have e := CapitalComplete.decision _ p.credits (ready f m t own p h)
  simp only [candidate,RecoveryTrace.result,CapitalTrace.mapped] at e
  rw [File.recoveryTrace,h]
  change p.finish = _
  unfold RecoveryPlan.finish
  rw [e]
  simp only [candidate,RecoveryTrace.result]
  split <;> rfl

theorem feasible (h : f.prepareRecovery m t own = .ok p) :
    f.recoveryTrace m t own = .ok (candidate p) ↔
      ∃ ps, Legal (candidate p).result.outlays p.credits ps := by
  rw [run f m t own p h,← review_iff]
  split <;> simp_all

theorem rejected (h : f.prepareRecovery m t own = .ok p) :
    f.recoveryTrace m t own = .error .repaymentAllocation ↔
      ¬ ∃ ps, Legal (candidate p).result.outlays p.credits ps := by
  rw [run f m t own p h,← review_iff]
  split <;> simp_all

theorem joint (tr : RecoveryTrace K P) :
    f.recoveryTrace m t own = .ok tr ↔
      ∃ q, f.prepareRecovery m t own = .ok q ∧ tr = candidate q ∧
        ∃ ps alloc, Common tr ps t alloc := by
  constructor
  · intro h
    obtain ⟨q,hq,_⟩ := passed (show (f.prepareRecovery m t own >>= RecoveryPlan.finish) = .ok tr from h)
    refine ⟨q,hq,?_,documents tr f m t own h⟩
    rw [run f m t own q hq] at h
    split at h
    · exact (Except.ok.inj h).symm
    contradiction
  · rintro ⟨q,hq,rfl,ps,_,w⟩
    exact (feasible f m t own q hq).mpr ⟨ps,w.plan⟩

end Obligations.Audit.CapitalDecision
