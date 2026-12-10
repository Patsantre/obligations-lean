import Lake
open Lake DSL

package «obligations»

@[default_target]
lean_lib Obligations where
  roots := #[`Obligations, `Audit.Counterexamples, `Audit.AssignmentSetoffCounterexamples, `Audit.BookModelAudit,
    `Audit.SuretyGuaranteeCounterexamples, `Audit.EarnestSecurityPaymentCounterexamples,
    `Audit.PenaltyDamagesCounterexamples, `Audit.InterestDamagesCounterexamples, `Audit.InKindDamagesCounterexamples]
