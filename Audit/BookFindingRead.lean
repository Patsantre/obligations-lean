import Audit.BookFindingConflict
import Lean.Elab.Term
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation
-- Ссылка на закрытое определение из исходного модуля в Lean 4.8.
-- При смене внутреннего имени сборка останавливается.
elab "beneficiaryFindingAt%" : term => do
  let n := Lean.Name.mkNum `_private.Obligations.BeneficiaryLiability 0 ++
    `Obligations.IndependentGuarantee.BeneficiaryLiability.findingAt
  unless (← Lean.getEnv).contains n do throwError "Не найдено определение выбора редакции"
  return Lean.mkConst n

def actual : List Finding → Moment → Except Issue Finding := beneficiaryFindingAt%

def advance (latest : Option Finding) (f : Finding) : Option Finding :=
  if latest.all (fun prior => prior.knownAt.before f.knownAt) then some f else latest

def scan (known : List Finding) (prior : Option Finding) : Except Issue (Option Finding) := do
  let mut latest := prior
  for f in known do
    if latest.all (fun a => a.knownAt.before f.knownAt) then latest := some f
  return latest

theorem scan_eq (known : List Finding) (prior : Option Finding) :
    scan known prior = .ok (known.foldl advance prior) := by
  induction known generalizing prior with
  | nil => rfl
  | cons f fs ih =>
    unfold scan at *
    dsimp only at *
    simp only [List.forIn_cons,List.foldl_cons]
    unfold advance
    by_cases h : prior.all (fun a : Finding => a.knownAt.before f.knownAt) = true <;> simp [h,bind,Except.bind,pure,Except.pure] at *
    all_goals first | exact ih _ | assumption

end Obligations.Audit.BookFinding
