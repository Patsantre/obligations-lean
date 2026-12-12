import Audit.SystematicSecurity

open Obligations.Audit.SystematicSecurity

example : firstDecision (exampleFile transferAt true) =
    .ok ("А", some (.assignment .isolated)) := rfl

namespace Obligations.Audit.SystematicSecurity
open Penalty

/-- При одной неделимой денежной единице в исходных данных ни одно
возможное решение по сумме не выводит расчёт из ошибки. -/
theorem singleUnitHasNoAward (choice : Option Nat) :
    decideAmount ⟨.contract, 1⟩ none facts choice = .error .decisionRequired ∨
    decideAmount ⟨.contract, 1⟩ none facts choice = .error .invalidAward := by
  cases choice with
  | none => exact Or.inl rfl
  | some amount =>
    right
    cases amount with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have tooLarge : 1 < n + 1 + 1 := by omega
        simp [decideAmount, facts, Findings.review, tooLarge, Bind.bind, Except.bind, pure, Except.pure]

end Obligations.Audit.SystematicSecurity
