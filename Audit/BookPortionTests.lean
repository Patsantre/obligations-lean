import Audit.BookPortionCommon
namespace Obligations.Audit.BookPortion
open ClaimTransfer

theorem resolved (p : Portion) (x : Row) :
    (Scope.mk p .ordinary .ordinary false none none .unresolved).divide x.balance true false =
        .ok ⟨x.assigned,false⟩ ↔ fits p x := by
  unfold Scope.divide fits
  cases p.resolve x.balance with
  | error e => exact iff_of_false (fun q => by cases q) (fun q => by cases q)
  | ok n =>
    simp [bind,Except.bind,pure,Except.pure]


def part : Scope := {principal := .fraction 1 3}

theorem examples : check [⟨0,0⟩,⟨12,4⟩,⟨9,3⟩] = true ∧
    check [⟨12,4⟩,⟨9,4⟩] = false ∧
    fits (.amount 4) ⟨12,4⟩ ∧ fits (.amount 4) ⟨9,4⟩ := by
  repeat' first | rfl | apply And.intro

theorem boundaries : part.divide 10 true false = .error .fractionalUnit ∧
    part.divide 12 false false = .error .divisibilityEvidence ∧
    ({part with divisible := some false}).divide 12 false false = .ok ⟨0,false⟩ ∧
    ({part with divisible := some true}).divide 12 false false = .error .burdenEvidence ∧
    ({part with divisible := some true, significantlyHarder := some false}).divide 12 false false =
      .ok ⟨4,false⟩ := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookPortion
