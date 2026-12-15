import Audit.BookAutonomyCommon
namespace Obligations.Audit.BookAutonomy
open IndependentGuarantee IndependentGuarantee.Independence
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem unrelated (g : Terms K P) (c : Case K P) (q : Demand K P) (t : Nat)
    (refs : List K) (ev : Demand K P → Nat → K → Option Bool)
    (agree : ∀ k ∈ g.requiredFacts, ev q t k = c.satisfies q t k) :
    ({g with relatedAgreements := refs}).claim {c with satisfies := ev} q t =
      g.claim c q t := onlyNamedEvidence g c q t ev agree

theorem separate {A : Type} (g : Terms K P) (c : Case K P)
    (q : Demand K P) (s : Supply K P A) (source : K → Option SupplyMeasure)
    (r₁ r₂ : RefundStatus) (f₁ f₂ : Security.Installments K P) (u v : K) (t : Nat)
    (debtor : f₁.debtor = f₂.debtor) (creditor : f₁.creditor = f₂.creditor)
    (id : f₁.id = f₂.id) :
    (positions g c q s source r₁ f₁ u t).map Positions.onGuarantor =
      (positions g c q s source r₂ f₂ v t).map Positions.onGuarantor := by
  cases h : s.caseFor g c source <;>
    cases bad : (f₂.debtor != g.principal || f₂.creditor != g.guarantor ||
      f₂.id = g.secured || f₂.id = g.id) <;>
    simp only [positions,h,debtor,creditor,id,bind,Except.bind,bad,Bool.false_eq_true,if_false,if_true] <;> rfl

variable {g : Terms K P}
def check (yes no : List (Line g)) : Bool :=
  no.all (fun n => !direct n) &&
  yes.all (fun l => direct l || decide (after (required yes) no ≤ day l))

theorem check_iff (yes no : List (Line g)) :
    check yes no = true ↔ ∃ a, explains yes no a := by
  rw [common_iff]
  simp [check,feasible,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true,Bool.or_eq_true,
    decide_eq_true_eq]
  intro _
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  cases direct l <;> simp

end Obligations.Audit.BookAutonomy
