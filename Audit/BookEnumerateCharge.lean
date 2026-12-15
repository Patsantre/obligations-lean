import Audit.BookEnumerateLoss
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open GuaranteeResponseConsistency.Liability
def amounts (h : Account) :=
  let full := max h.interest h.sameDelayLoss + h.otherLoss
  let cap := min full (h.available.getD full)
  match h.conduct with
  | .absenceOfIntentProved => [cap]
  | .intentional | .absenceNotProvedInCourt => [full]
  | .unresolved => if cap = full then [full] else [cap,full]

def charges (h : Account) := (amounts h).map fun n => (n,n-h.credited)

theorem charges_exact (a : Assessment Account Unit) (v : Nat × Nat) :
    v ∈ charges a.history ↔ Witness chargeModel a v := by
  have eq : Witness chargeModel a v ↔ chargeModel.possible a v := by
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    intro _ _ f rule
    cases f with
    | assessed n => exact ((charge_exact _ _).mp rule).2 _ h.1
    | balance n =>
      obtain ⟨x,hx,rfl⟩ := rule
      exact h.2.trans (congrArg (fun m => m - a.history.credited)
        (((charge_exact _ _).mp hx).2 _ h.1))
    | lowerBound n | upperBound n => exact rule _ h.1
  rw [eq,charges,List.mem_map]
  let h := a.history
  let full := max h.interest h.sameDelayLoss + h.otherLoss
  let cap := min full (h.available.getD full)
  have ok (n : Nat) : n ∈ amounts h ↔
      match h.conduct with
      | .absenceOfIntentProved => n = cap
      | .intentional | .absenceNotProvedInCourt => n = full
      | .unresolved => n = cap ∨ n = full := by
    cases c : h.conduct <;> simp [amounts,c,cap,full]
    split <;> simp_all
  constructor
  · rintro ⟨n,b,rfl⟩
    exact ⟨(ok n).mp b,rfl⟩
  exact fun w => ⟨v.1,(ok _).mpr w.1,Prod.ext rfl w.2.symm⟩

end Obligations.Audit.BookEnumerate
