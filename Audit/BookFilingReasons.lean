import Audit.BookFilingActual
namespace Obligations.Audit.BookFiling
open IndependentGuarantee IndependentGuarantee.Presentation
open Surety (Moment)
variable {K P : Type}

variable [DecidableEq K] [DecidableEq P]
variable (f : Filing K P) (p : Policy K) (q : Commencement.When)

theorem unresolved_reason (why : Defect K) :
    f.inspect {p with supplements := .unresolved} q = .ok (.defective why) ↔
      (∃ earlier, f.inspect {p with supplements := .together} q = .ok (.defective earlier)) ∧
      f.inspect {p with supplements := .linked} q = .ok (.defective why) := by
  rw [inspect_eq,corrected_reason]

theorem unresolved_complete (u : Times) :
    f.inspect {p with supplements := .unresolved} q = .ok (.assembled u) ↔
      f.inspect {p with supplements := .together} q = .ok (.assembled u) ∧
      f.inspect {p with supplements := .linked} q = .ok (.assembled u) := by
  rw [inspect_eq,assembled]

def dossier : Variation.File String String :=
  {original := {BookBank.document (BookCashBankTests.L BookCashBankTests.over) with
      presentation := policy .unresolved}
   caseData := {sentOn := some 12,filings := some [filing]}}

def reasons := do
  let status ← dossier.filingStatus filing.main.demand ⟨14,2⟩
  dossier.refusalReasons filing status ⟨14,2⟩

theorem single_objection :
    dossier.filingStatus filing.main.demand ⟨14,2⟩ = .ok (.defective (.missing "акт")) ∧
    reasons = .ok [.nonconforming (.missing "акт")] := by exact ⟨rfl,rfl⟩

end Obligations.Audit.BookFiling
