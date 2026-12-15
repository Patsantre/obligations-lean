import Audit.BookIntakeFiling
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (v : Award String Party)

variable (time : Moment) (action : GuaranteeResponse.Route String Party)
def holdTestBank (r : Examination.Report String Party) (s : Suspension String) :=
  decide (r.asOf = time ∧ r.refusalReasons = [] ∧ r.outstanding = some (bankRight l) ∧
    r.asOf.before s.act.start = false ∧ s.act.start.before s.actualEnd = true ∧
    s.authority s.act.start = .justified)

def observedTest :=
  match phase l time with
  | .ok (some ⟨r,some s,out⟩) =>
    decide (out = action) && holdTestBank l time r s && decide (disposition r (some s) = action)
  | _ => false

theorem observed_exact : observedTest l time action = true ↔ observed l time action := by
  constructor
  · unfold observedTest
    cases h : phase l time with
    | error _ => simp
    | ok x =>
      cases x with
      | none => simp
      | some z =>
        obtain ⟨r,_|s,out⟩ := z
        · simp
        simp only [Bool.and_eq_true,holdTestBank,decide_eq_true_iff]
        rintro ⟨⟨rfl,supported⟩,eq⟩
        exact ⟨r,s,h,supported,eq⟩
  rintro ⟨r,s,run,supported,eq⟩
  simp only [observedTest,run,Bool.and_eq_true,decide_eq_true_iff,holdTestBank]
  exact ⟨⟨trivial,supported⟩,eq⟩

end Obligations.Audit.BookFill.Intake
