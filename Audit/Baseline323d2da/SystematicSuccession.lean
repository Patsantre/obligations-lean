import Audit.SystematicSuccession

/-! Исторический контрпример к ревизии 323d2da. Проверяется на этой
ревизии через run-systematic.sh. Проверки текущего правила — в DeathExamples. -/
open Obligations.Audit.SystematicSuccession

example : health "супруг" = .ok (.claim "супруг" 100) := rfl
