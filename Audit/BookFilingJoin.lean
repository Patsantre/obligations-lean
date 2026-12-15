import Audit.BookFilingExample
import Lean.Elab.Term
namespace Obligations.Audit.BookFiling
open IndependentGuarantee IndependentGuarantee.Presentation
open Surety (Moment)
variable {K P : Type}

open Lean in
elab "filingImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.GuaranteePresentation 0 ++
    `Obligations.IndependentGuarantee.Presentation ++ id.getId
  return mkConst n

abbrev assemble := filingImpl% Filing.assemble
abbrev contents := filingImpl% Filing.inspectContents



variable [DecidableEq K] [DecidableEq P]
def combine (one both : Except Presentation.Issue (Record K)) : Except Presentation.Issue (Record K) := do
  let a ← one
  let b ← both
  reconcile a b

theorem self (a : Except Presentation.Issue (Record K)) : combine a a = a := by
  cases a <;> simp [combine,bind,Except.bind,reconcile]

theorem corrected_reason (a b : Except Presentation.Issue (Record K)) (why : Defect K) :
    combine a b = .ok (.defective why) ↔
      (∃ earlier, a = .ok (.defective earlier)) ∧ b = .ok (.defective why) := by
  cases a with
  | error => simp [combine,bind,Except.bind]
  | ok x =>
    cases b with
    | error => simp [combine,bind,Except.bind]
    | ok y =>
      cases x <;> cases y <;> simp [combine,bind,Except.bind,reconcile]
      split <;> simp_all

theorem assembled (a b : Except Presentation.Issue (Record K)) (u : Times) :
    combine a b = .ok (.assembled u) ↔
      a = .ok (.assembled u) ∧ b = .ok (.assembled u) := by
  cases a with
  | error => simp [combine,bind,Except.bind]
  | ok x =>
    cases b with
    | error => simp [combine,bind,Except.bind]
    | ok y =>
      cases x <;> cases y <;> simp [combine,bind,Except.bind,reconcile] <;> split <;> simp_all
      rintro rfl rfl; contradiction

end Obligations.Audit.BookFiling
