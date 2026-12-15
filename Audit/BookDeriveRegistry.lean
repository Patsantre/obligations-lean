import Audit.BookDeriveChoice
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def get : (p : Paragraph) → Option (Program p)
  | ⟨.liability,⟨0,_⟩⟩ => some (constant (lift FullDamages_damages))
  | ⟨.liability,⟨1,_⟩⟩ => some (constant (lift CoverPrice_cover))
  | ⟨.liability,⟨10,_⟩⟩ => some (constant (lift Performer_actor))
  | ⟨.liability,⟨12,_⟩⟩ => some (constant (lift CreditorFault_credit))
  | ⟨.liability,⟨13,_⟩⟩ => some (constant (lift MutualDelay_delay))
  | ⟨.liability,⟨15,_⟩⟩ => some (constant (lift IndemnityAutonomy_indemnity))
  | ⟨.liability,⟨2,_⟩⟩ => some (constant (lift OffsetDamages_offset))
  | ⟨.liability,⟨3,_⟩⟩ => some (constant (lift DefaultInterest_interest))
  | ⟨.liability,⟨4,_⟩⟩ => some (constant (lift CompensatedPerformance_performance))
  | ⟨.liability,⟨5,_⟩⟩ => some (constant (lift ReplacementWork_work))
  | ⟨.liability,⟨6,_⟩⟩ => some (constant (lift IndividualThing_thing))
  | ⟨.liability,⟨7,_⟩⟩ => some (constant (lift SubsidiaryBalance_subsidiary))
  | ⟨.liability,⟨8,_⟩⟩ => some (constant (lift LiabilityCap_limit))
  | ⟨.liability,⟨9,_⟩⟩ => some (constant (lift Responsibility_episode))
  | ⟨.notion,⟨0,_⟩⟩ => some (constant (lift PersonalDefence_personalDefence))
  | ⟨.notion,⟨1,_⟩⟩ => some (offer)
  | ⟨.notion,⟨3,_⟩⟩ => some (choose)
  | ⟨.notion,⟨4,_⟩⟩ => some (constant (lift facultative))
  | ⟨.notion,⟨5,_⟩⟩ => some (constant (lift InKind_court))
  | ⟨.performance,⟨0,_⟩⟩ => some (standards)
  | ⟨.performance,⟨1,_⟩⟩ => some (constant (lift allocation))
  | ⟨.performance,⟨10,_⟩⟩ => some (constant (lift Currency_currency))
  | ⟨.performance,⟨11,_⟩⟩ => some (constant (lift UseInterest_period))
  | ⟨.performance,⟨12,_⟩⟩ => some (constant (lift Maintenance_maintenance))
  | ⟨.performance,⟨14,_⟩⟩ => some (constant distribution)
  | ⟨.performance,⟨17,_⟩⟩ => some (constant (lift Plural_several))
  | ⟨.performance,⟨18,_⟩⟩ => some (constant (lift Plural_solidary))
  | ⟨.performance,⟨2,_⟩⟩ => some (constant (lift costs))
  | ⟨.performance,⟨21,_⟩⟩ => some (constant (lift Recourse_recourse))
  | ⟨.performance,⟨22,_⟩⟩ => some (constant (lift SolidaryCreditor_creditors))
  | ⟨.performance,⟨23,_⟩⟩ => some (constant (lift deposit))
  | ⟨.performance,⟨24,_⟩⟩ => some (constant (lift Conditional_conditional))
  | ⟨.performance,⟨25,_⟩⟩ => some (constant (lift Reciprocal_reciprocal))
  | ⟨.performance,⟨3,_⟩⟩ => some (constant (lift exercise))
  | ⟨.performance,⟨5,_⟩⟩ => some (constant received)
  | ⟨.performance,⟨6,_⟩⟩ => some (constant paidByThird)
  | ⟨.performance,⟨7,_⟩⟩ => some (constant dated)
  | ⟨.performance,⟨8,_⟩⟩ => some (constant (lift EarlyPerformance_early))
  | ⟨.performance,⟨9,_⟩⟩ => some (constant (lift Wire_bank))
  | ⟨.security,⟨0,_⟩⟩ => some (constant (lift principal))
  | ⟨.security,⟨1,_⟩⟩ => some (constant (lift Penalty_penalty))
  | ⟨.security,⟨10,_⟩⟩ => some (constant (lift Surety_repeat))
  | ⟨.security,⟨12,_⟩⟩ => some (constant (lift IndependentGuarantee_guarantee))
  | ⟨.security,⟨14,_⟩⟩ => some (constant (lift IndependentGuarantee_revision))
  | ⟨.security,⟨15,_⟩⟩ => some (constant (lift IndependentGuarantee_Assignment_assignment))
  | ⟨.security,⟨16,_⟩⟩ => some (constant dispatch)
  | ⟨.security,⟨17,_⟩⟩ => some (constant (lift GuaranteePacket_packet))
  | ⟨.security,⟨20,_⟩⟩ => some (constant (lift GuaranteeResponse_hold))
  | ⟨.security,⟨22,_⟩⟩ => some (constant (lift GuaranteeTermination_termination))
  | ⟨.security,⟨23,_⟩⟩ => some (constant (lift GuaranteeCover_cover))
  | ⟨.security,⟨24,_⟩⟩ => some (constant earnest)
  | ⟨.security,⟨26,_⟩⟩ => some (constant (lift SecurityFund_credit))
  | ⟨.security,⟨5,_⟩⟩ => some (constant (lift Surety_surety))
  | ⟨.security,⟨9,_⟩⟩ => some (constant (lift proceeds))
  | ⟨.succession,⟨0,_⟩⟩ => some (constant (lift ClaimTransfer_transfer))
  | ⟨.succession,⟨10,_⟩⟩ => some (constant (lift AssignmentRisk_risk))
  | ⟨.succession,⟨11,_⟩⟩ => some (constant (lift DebtAssumption_transfer))
  | ⟨.succession,⟨12,_⟩⟩ => some (constant (lift AssumedDefence_defence))
  | ⟨.succession,⟨13,_⟩⟩ => some (constant (lift AssumedAct_act))
  | ⟨.succession,⟨14,_⟩⟩ => some (constant (lift StatutoryDebt_inheritance))
  | ⟨.succession,⟨15,_⟩⟩ => some (constant (lift ContractTransfer_contract))
  | ⟨.succession,⟨3,_⟩⟩ => some (constant (lift AssignmentNotice_notice))
  | ⟨.succession,⟨4,_⟩⟩ => some (constant (lift TransferredDefence_defence))
  | ⟨.succession,⟨5,_⟩⟩ => some (constant (lift StatutoryFunding_funding))
  | ⟨.succession,⟨6,_⟩⟩ => some (constant (lift CessionAdmission_cession))
  | ⟨.succession,⟨7,_⟩⟩ => some (constant (lift FutureAssignment_future))
  | ⟨.succession,⟨8,_⟩⟩ => some (constant (lift CessionRegistration_registration))
  | ⟨.succession,⟨9,_⟩⟩ => some (constant (lift AssignmentTurnover_turnover))
  | ⟨.termination,⟨0,_⟩⟩ => some (constant (lift AccordDischarge_accord))
  | ⟨.termination,⟨1,_⟩⟩ => some (constant settlement)
  | ⟨.termination,⟨11,_⟩⟩ => some (constant (lift PersonalLiquidation_joint_termination))
  | ⟨.termination,⟨3,_⟩⟩ => some (constant posting)
  | ⟨.termination,⟨4,_⟩⟩ => some (constant (lift SetoffAmount_barred))
  | ⟨.termination,⟨5,_⟩⟩ => some (constant (lift SetoffAmount_assignment))
  | ⟨.termination,⟨6,_⟩⟩ => some (constant (lift BondConfusion_bond))
  | ⟨.termination,⟨7,_⟩⟩ => some (constant consent)
  | ⟨.termination,⟨8,_⟩⟩ => some (constant (lift ForgivenessConsent_release))
  | ⟨.termination,⟨9,_⟩⟩ => some (constant (lift AlternativePerformance_alternative))
  | _ => none

theorem total : rootsNeeded.all (fun q => (get q).isSome) = true := rfl

def runOne (p : Paragraph) (args : (entry p).schema.Parameters)
    (a : Assessment (instanceAt p args).History (instanceAt p args).Reading)
    (f : Needed p args a) := (get p).bind fun g => (g args a f).val

theorem sound (p : Paragraph) (args : (entry p).schema.Parameters)
    (a : Assessment (instanceAt p args).History (instanceAt p args).Reading)
    (f : Needed p args a) (root : p ∈ rootsNeeded) (valid : (instanceAt p args).model.admissible a) :
    ∃ y, runOne p args a f = some y ∧ Witness (instanceAt p args).model a y := by
  have ok := List.all_eq_true.mp total p root
  unfold runOne
  cases h : get p with
  | none => simp [h] at ok
  | some g => exact (g args a f).property valid

end Obligations.Audit.BookDerive
