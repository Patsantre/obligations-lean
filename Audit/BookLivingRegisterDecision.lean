import Audit.BookLivingRegisterShift
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

abbrev View := Mode → Gross × (Option Nat → Option (Nat → Snapshot))
def result (x : Case) : View := fun m =>
  (totals x m, fun i => if i ∈ options (bank x) then some (observed (file x m i)) else none)

def writes (x : Case) (b : BookFXRegister.Entry) (y : View) :=
  ∀ m, priced x m (y m).1 ∧ ∀ i, if i ∈ options b then
    ∃ timeline, (y m).2 i = some timeline ∧ ∀ d, accounts (file x m i) d (timeline d)
    else (y m).2 i = none

theorem writesExact (x : Case) (y : View) : writes x (bank x) y ↔ y = result x := by
  simp only [writes,pricedExact,accountsExact]
  constructor
  · intro h
    funext m
    refine Prod.ext (h m).1 ?_
    funext i
    have t := (h m).2 i
    by_cases u : i ∈ options (bank x)
    · rw [if_pos u] at t
      obtain ⟨z,e,q⟩ := t
      simp only [result,if_pos u,e,funext q]
    simpa only [result,if_neg u] using t
  rintro rfl m
  refine ⟨rfl,?_⟩
  intro i
  split
  · exact ⟨observed (file x m i),by simp [result, *],fun _ => rfl⟩
  simp [result, *]

def agree (x w : Case) := rules.all fun m =>
  decide (totals x m = totals w m) &&
    (options (bank x)).all fun i => compareDays (file x m i) (file w m i)

theorem agreeExact (x w : Case) (eq : bank x = bank w) :
    agree x w = true ↔ result x = result w := by
  simp only [agree,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,compareExact]
  constructor
  · intro h
    funext m
    obtain ⟨a,b⟩ := h m (by cases m <;> simp [rules])
    refine Prod.ext a ?_
    funext i
    by_cases u : i ∈ options (bank x)
    · simp only [result,← eq,if_pos u,b i u]
    simp only [result,← eq,if_neg u]
  intro h m _
  have e := congrFun h m
  refine ⟨congrArg Prod.fst e,?_⟩
  intro i u
  simpa only [result,← eq,if_pos u,Option.some.injEq] using congrFun (congrArg Prod.snd e) i

end Obligations.Audit.BookLivingRegister
