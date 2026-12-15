import Audit.BookPortfolioModel
namespace Obligations.Audit.BookFill
open Consistency Composition BookReadings BookChronology BookSuretyPayment
variable {H I : Type} {r : Profile}
namespace Portfolio
variable (p : I → SectionPlan H r) (links : Links I)
variable (scope : (I → H) → Prop)

theorem all_histories :
    JointlyRealizable (combined p links (fun _ => True)) ↔
      ∀ x z, Joined links x z → ∀ u v, (x.1 = z.1 → u = v) →
        (p x.1).low u x.2 ≤ (p z.1).high v z.2 := by
  rw [joint_iff]
  constructor
  · intro test x z path u v compatible
    let _ : DecidableEq I := Classical.typeDecidableEq _
    let h := fun i => if i = x.1 then u else v
    have left : h x.1 = u := if_pos rfl
    have right : h z.1 = v := by
      by_cases e : z.1 = x.1
      · exact (if_pos e).trans (compatible e.symm)
      exact if_neg e
    have le := test h trivial x z path
    unfold lower upper at le
    rw [left,right] at le
    exact le
  intro test h _ x z path
  exact test x z path _ _ (fun eq => congrArg h eq)

theorem by_selection (pick : (I → H) → Address I → Nat)
    (bounds : ∀ h, scope h → ∀ x, lower p h x ≤ pick h x ∧ pick h x ≤ upper p h x)
    (same : ∀ h, scope h → ∀ x z, links x z → pick h x = pick h z) :
    JointlyRealizable (combined p links scope) :=
  (joint_iff ..).mpr (fun h ok => (intervals_exact ..).mp ⟨pick h,bounds h ok,same h ok⟩)

end Portfolio
end Obligations.Audit.BookFill
