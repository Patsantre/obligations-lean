import Audit.FamilyComposition
import Audit.PersonalDefenceConsistency
import Audit.PartialPerformanceConsistency
import Audit.ChoiceConsistency
import Audit.InKindConsistency
import Audit.ProperPerformanceConsistency
import Audit.IntercreditorConsistency
import Audit.PerformanceCostConsistency
import Audit.UnilateralConsistency
import Audit.RecipientConsistency
import Audit.ThirdPartyConsistency
import Audit.DatedPaymentConsistency
import Audit.EarlyPerformanceConsistency
import Audit.WireConsistency
import Audit.CurrencyConsistency
import Audit.UseInterestConsistency
import Audit.MaintenanceConsistency
import Audit.PaymentConsistency
import Audit.PluralConsistency
import Audit.RecourseConsistency
import Audit.SolidaryCreditorConsistency
import Audit.DepositConsistency
import Audit.ConditionalConsistency
import Audit.ReciprocalConsistency
import Audit.SecurityConsistency
import Audit.PenaltyConsistency
import Audit.SuretyConsistency
import Audit.IndependentGuaranteeConsistency
import Audit.GuaranteeReleaseConsistency
import Audit.GuaranteePacketConsistency
import Audit.GuaranteeLossConsistency
import Audit.GuaranteeResponseConsistency
import Audit.GuaranteeTerminationConsistency
import Audit.GuaranteeCoverConsistency
import Audit.EarnestConsistency
import Audit.SecurityFundConsistency
import Audit.ClaimTransferConsistency
import Audit.AssignmentNoticeConsistency
import Audit.TransferredDefenceConsistency
import Audit.StatutoryFundingConsistency
import Audit.CessionAdmissionConsistency
import Audit.FutureAssignmentConsistency
import Audit.CessionRegistrationConsistency
import Audit.AssignmentTurnoverConsistency
import Audit.AssignmentRiskConsistency
import Audit.DebtAssumptionConsistency
import Audit.AssumedDefenceConsistency
import Audit.AssumedActConsistency
import Audit.StatutoryDebtConsistency
import Audit.ContractTransferConsistency
import Audit.FullDamagesConsistency
import Audit.CoverPriceConsistency
import Audit.OffsetDamagesConsistency
import Audit.DefaultInterestConsistency
import Audit.CompensatedPerformanceConsistency
import Audit.ReplacementWorkConsistency
import Audit.IndividualThingConsistency
import Audit.SubsidiaryBalanceConsistency
import Audit.LiabilityCapConsistency
import Audit.ResponsibilityConsistency
import Audit.PerformerConsistency
import Audit.CreditorFaultConsistency
import Audit.MutualDelayConsistency
import Audit.IndemnityAutonomyConsistency
import Audit.AccordDischargeConsistency
import Audit.PaymentDischargeConsistency
import Audit.SetoffPostingConsistency
import Audit.SetoffAmountConsistency
import Audit.BondConfusionConsistency
import Audit.NovationConsentConsistency
import Audit.ForgivenessConsentConsistency
import Audit.AlternativePerformanceConsistency
import Audit.PersonalLiquidationConsistency

namespace Obligations.Audit.Paragraphs
open Consistency

inductive Chapter where
  | notion | performance | security | succession | liability | termination

abbrev count : Chapter → Nat
  | .notion => 6
  | .performance => 26
  | .security => 28
  | .succession => 16
  | .liability => 16
  | .termination => 13

example : count .notion + count .performance + count .security + count .succession +
    count .liability + count .termination = 105 := rfl

/-- Специализация применяет к исходной теореме её действительные параметры. -/
inductive Specializes (m : Model H R N C F O) : Prop → Prop where
  | direct : Specializes m (JointlyRealizable m)
  | typeArg {f : Type → Prop} (x : Type) :
      Specializes m (f x) → Specializes m (∀ t, f t)
  | arg {A : Type} {f : A → Prop} (x : A) :
      Specializes m (f x) → Specializes m (∀ t, f t)

theorem Specializes.realizable {m : Model H R N C F O} (h : Specializes m s) :
    s → JointlyRealizable m := by
  induction h with
  | direct => exact id
  | typeArg x _ ih => exact fun proof => ih (proof x)
  | arg x _ ih => exact fun proof => ih (proof x)

structure InstanceOf (s : Prop) where
  History : Type
  Reading : Type
  Rule : Type
  Claim : Type
  Finding : Type
  Outcome : Type
  model : Model History Reading Rule Claim Finding Outcome
  registered : Specializes model s

inductive LocalStatement : Prop → Prop where
  | joint (m : Model H R N C F O) : LocalStatement (JointlyRealizable m)
  | types {f : Type → Prop} : (∀ x, LocalStatement (f x)) → LocalStatement (∀ x, f x)
  | args {A : Type} {f : A → Prop} : (∀ x, LocalStatement (f x)) → LocalStatement (∀ x, f x)

/-- Аргументы извлекаются из формулировки локальной теоремы. Тип
каждого следующего аргумента может зависеть от уже выбранных. -/
structure Schema (s : Prop) where
  form : LocalStatement s
  Parameters : Type 1
  instantiate : Parameters → InstanceOf s

private def Schema.joint (m : Model H R N C F O) : Schema (JointlyRealizable m) :=
  ⟨.joint m,PUnit,fun _ => ⟨_,_,_,_,_,_,m,.direct⟩⟩

private def Schema.types {f : Type → Prop} (next : ∀ x, Schema (f x)) : Schema (∀ x, f x) :=
  ⟨.types (fun x => (next x).form),(x : Type) × (next x).Parameters,fun ⟨x,rest⟩ =>
    let i := (next x).instantiate rest
    ⟨_,_,_,_,_,_,i.model,.typeArg x i.registered⟩⟩

private def Schema.args {A : Type} {f : A → Prop} (next : ∀ x, Schema (f x)) : Schema (∀ x, f x) :=
  ⟨.args (fun x => (next x).form),(x : A) × (next x).Parameters,fun ⟨x,rest⟩ =>
    let i := (next x).instantiate rest
    ⟨_,_,_,_,_,_,i.model,.arg x i.registered⟩⟩

structure Certificate where
  statement : Prop
  proved : statement
  schema : Schema statement

def Certificate.localForm (c : Certificate) : LocalStatement c.statement := c.schema.form

private def certified {p : Prop} (proof : p) (schema : Schema p) : Certificate :=
  ⟨p,proof,schema⟩

local macro "local_proof " t:term : term =>
  `(certified $t (by
    repeat first
      | exact Schema.joint _
      | apply Schema.types
        intro x
      | apply Schema.args
        intro x))

/-- Индекс внутри главы начинается с нуля. -/
def certificate : (chapter : Chapter) → Fin (count chapter) → Certificate
  | .notion, ⟨0,_⟩ => local_proof @PersonalDefenceConsistency.personalDefence_realizable
  | .notion, ⟨1,_⟩ => local_proof @PartialPerformanceConsistency.partialOffer_realizable
  | .notion, ⟨2,_⟩ => local_proof @PersonalDefenceConsistency.personalDefence_realizable
  | .notion, ⟨3,_⟩ => local_proof @ChoiceConsistency.alternative_realizable
  | .notion, ⟨4,_⟩ => local_proof @ChoiceConsistency.facultative_realizable
  | .notion, ⟨5,_⟩ => local_proof @InKindConsistency.court_realizable
  | .notion, ⟨k+6,h⟩ => by change k+6 < 6 at h; omega
  | .performance, ⟨0,_⟩ => local_proof @ProperPerformanceConsistency.performance_realizable
  | .performance, ⟨1,_⟩ => local_proof @IntercreditorConsistency.allocation_realizable
  | .performance, ⟨2,_⟩ => local_proof @PerformanceCostConsistency.transfer_realizable
  | .performance, ⟨3,_⟩ => local_proof @UnilateralConsistency.exercise_realizable
  | .performance, ⟨4,_⟩ => local_proof @PartialPerformanceConsistency.partialOffer_realizable
  | .performance, ⟨5,_⟩ => local_proof @RecipientConsistency.recipient_realizable
  | .performance, ⟨6,_⟩ => local_proof @ThirdPartyConsistency.payment_realizable
  | .performance, ⟨7,_⟩ => local_proof @DatedPaymentConsistency.datedPayment_realizable
  | .performance, ⟨8,_⟩ => local_proof @EarlyPerformanceConsistency.early_realizable
  | .performance, ⟨9,_⟩ => local_proof @WireConsistency.bank_realizable
  | .performance, ⟨10,_⟩ => local_proof @CurrencyConsistency.currency_realizable
  | .performance, ⟨11,_⟩ => local_proof @UseInterestConsistency.period_realizable
  | .performance, ⟨12,_⟩ => local_proof @MaintenanceConsistency.maintenance_realizable
  | .performance, ⟨13,_⟩ => local_proof @PerformanceCostConsistency.transfer_realizable
  | .performance, ⟨14,_⟩ => local_proof @PaymentConsistency.distribution_realizable
  | .performance, ⟨15,_⟩ => local_proof @ChoiceConsistency.alternative_realizable
  | .performance, ⟨16,_⟩ => local_proof @ChoiceConsistency.facultative_realizable
  | .performance, ⟨17,_⟩ => local_proof @PluralConsistency.several_realizable
  | .performance, ⟨18,_⟩ => local_proof @PluralConsistency.solidary_realizable
  | .performance, ⟨19,_⟩ => local_proof @PluralConsistency.solidary_realizable
  | .performance, ⟨20,_⟩ => local_proof @PluralConsistency.solidary_realizable
  | .performance, ⟨21,_⟩ => local_proof @RecourseConsistency.recourse_realizable
  | .performance, ⟨22,_⟩ => local_proof @SolidaryCreditorConsistency.creditors_realizable
  | .performance, ⟨23,_⟩ => local_proof @DepositConsistency.deposit_realizable
  | .performance, ⟨24,_⟩ => local_proof @ConditionalConsistency.conditional_realizable
  | .performance, ⟨25,_⟩ => local_proof @ReciprocalConsistency.reciprocal_realizable
  | .performance, ⟨k+26,h⟩ => by change k+26 < 26 at h; omega
  | .security, ⟨0,_⟩ => local_proof @SecurityConsistency.security_realizable
  | .security, ⟨1,_⟩ => local_proof @PenaltyConsistency.penalty_realizable
  | .security, ⟨2,_⟩ => local_proof @PenaltyConsistency.penalty_realizable
  | .security, ⟨3,_⟩ => local_proof @PenaltyConsistency.penalty_realizable
  | .security, ⟨4,_⟩ => local_proof @PenaltyConsistency.court_realizable
  | .security, ⟨5,_⟩ => local_proof @SuretyConsistency.surety_realizable
  | .security, ⟨6,_⟩ => local_proof @SuretyConsistency.surety_realizable
  | .security, ⟨7,_⟩ => local_proof @SuretyConsistency.surety_realizable
  | .security, ⟨8,_⟩ => local_proof @SuretyConsistency.surety_realizable
  | .security, ⟨9,_⟩ => local_proof @SuretyConsistency.proceeds_realizable
  | .security, ⟨10,_⟩ => local_proof @SuretyConsistency.repeat_realizable
  | .security, ⟨11,_⟩ => local_proof @SuretyConsistency.filing_realizable
  | .security, ⟨12,_⟩ => local_proof @IndependentGuaranteeConsistency.guarantee_realizable
  | .security, ⟨13,_⟩ => local_proof @IndependentGuaranteeConsistency.guarantee_realizable
  | .security, ⟨14,_⟩ => local_proof @IndependentGuaranteeConsistency.revision_realizable
  | .security, ⟨15,_⟩ => local_proof @IndependentGuaranteeConsistency.Assignment.assignment_realizable
  | .security, ⟨16,_⟩ => local_proof @GuaranteeReleaseConsistency.dispatch_realizable
  | .security, ⟨17,_⟩ => local_proof @GuaranteePacketConsistency.packet_realizable
  | .security, ⟨18,_⟩ => local_proof @GuaranteePacketConsistency.packet_realizable
  | .security, ⟨19,_⟩ => local_proof @GuaranteeLossConsistency.loss_realizable
  | .security, ⟨20,_⟩ => local_proof @GuaranteeResponseConsistency.hold_realizable
  | .security, ⟨21,_⟩ => local_proof @GuaranteeResponseConsistency.Liability.charge_realizable
  | .security, ⟨22,_⟩ => local_proof @GuaranteeTerminationConsistency.termination_realizable
  | .security, ⟨23,_⟩ => local_proof @GuaranteeCoverConsistency.cover_realizable
  | .security, ⟨24,_⟩ => local_proof @EarnestConsistency.earnest_realizable
  | .security, ⟨25,_⟩ => local_proof @EarnestConsistency.earnest_realizable
  | .security, ⟨26,_⟩ => local_proof @SecurityFundConsistency.credit_realizable
  | .security, ⟨27,_⟩ => local_proof @SecurityFundConsistency.credit_realizable
  | .security, ⟨k+28,h⟩ => by change k+28 < 28 at h; omega
  | .succession, ⟨0,_⟩ => local_proof @ClaimTransferConsistency.transfer_realizable
  | .succession, ⟨1,_⟩ => local_proof @ClaimTransferConsistency.transfer_realizable
  | .succession, ⟨2,_⟩ => local_proof @ClaimTransferConsistency.transfer_realizable
  | .succession, ⟨3,_⟩ => local_proof @AssignmentNoticeConsistency.notice_realizable
  | .succession, ⟨4,_⟩ => local_proof @TransferredDefenceConsistency.defence_realizable
  | .succession, ⟨5,_⟩ => local_proof @StatutoryFundingConsistency.funding_realizable
  | .succession, ⟨6,_⟩ => local_proof @CessionAdmissionConsistency.cession_realizable
  | .succession, ⟨7,_⟩ => local_proof @FutureAssignmentConsistency.future_realizable
  | .succession, ⟨8,_⟩ => local_proof @CessionRegistrationConsistency.registration_realizable
  | .succession, ⟨9,_⟩ => local_proof @AssignmentTurnoverConsistency.turnover_realizable
  | .succession, ⟨10,_⟩ => local_proof @AssignmentRiskConsistency.risk_realizable
  | .succession, ⟨11,_⟩ => local_proof @DebtAssumptionConsistency.transfer_realizable
  | .succession, ⟨12,_⟩ => local_proof @AssumedDefenceConsistency.defence_realizable
  | .succession, ⟨13,_⟩ => local_proof @AssumedActConsistency.act_realizable
  | .succession, ⟨14,_⟩ => local_proof @StatutoryDebtConsistency.inheritance_realizable
  | .succession, ⟨15,_⟩ => local_proof @ContractTransferConsistency.contract_realizable
  | .succession, ⟨k+16,h⟩ => by change k+16 < 16 at h; omega
  | .liability, ⟨0,_⟩ => local_proof @FullDamagesConsistency.damages_realizable
  | .liability, ⟨1,_⟩ => local_proof @CoverPriceConsistency.cover_realizable
  | .liability, ⟨2,_⟩ => local_proof @OffsetDamagesConsistency.offset_realizable
  | .liability, ⟨3,_⟩ => local_proof @DefaultInterestConsistency.interest_realizable
  | .liability, ⟨4,_⟩ => local_proof @CompensatedPerformanceConsistency.performance_realizable
  | .liability, ⟨5,_⟩ => local_proof @ReplacementWorkConsistency.work_realizable
  | .liability, ⟨6,_⟩ => local_proof @IndividualThingConsistency.thing_realizable
  | .liability, ⟨7,_⟩ => local_proof @SubsidiaryBalanceConsistency.subsidiary_realizable
  | .liability, ⟨8,_⟩ => local_proof @LiabilityCapConsistency.limit_realizable
  | .liability, ⟨9,_⟩ => local_proof @ResponsibilityConsistency.episode_realizable
  | .liability, ⟨10,_⟩ => local_proof @PerformerConsistency.actor_realizable
  | .liability, ⟨11,_⟩ => local_proof @PerformerConsistency.actor_realizable
  | .liability, ⟨12,_⟩ => local_proof @CreditorFaultConsistency.credit_realizable
  | .liability, ⟨13,_⟩ => local_proof @MutualDelayConsistency.delay_realizable
  | .liability, ⟨14,_⟩ => local_proof @MutualDelayConsistency.delay_realizable
  | .liability, ⟨15,_⟩ => local_proof @IndemnityAutonomyConsistency.indemnity_realizable
  | .liability, ⟨k+16,h⟩ => by change k+16 < 16 at h; omega
  | .termination, ⟨0,_⟩ => local_proof @AccordDischargeConsistency.accord_realizable
  | .termination, ⟨1,_⟩ => local_proof @PaymentDischargeConsistency.settlement_realizable
  | .termination, ⟨2,_⟩ => local_proof @AccordDischargeConsistency.accord_realizable
  | .termination, ⟨3,_⟩ => local_proof @SetoffPostingConsistency.posting_realizable
  | .termination, ⟨4,_⟩ => local_proof @SetoffAmountConsistency.barred_realizable
  | .termination, ⟨5,_⟩ => local_proof @SetoffAmountConsistency.assignment_realizable
  | .termination, ⟨6,_⟩ => local_proof @BondConfusionConsistency.bond_realizable
  | .termination, ⟨7,_⟩ => local_proof @NovationConsentConsistency.consent_realizable
  | .termination, ⟨8,_⟩ => local_proof @ForgivenessConsentConsistency.release_realizable
  | .termination, ⟨9,_⟩ => local_proof @AlternativePerformanceConsistency.alternative_realizable
  | .termination, ⟨10,_⟩ => local_proof @AlternativePerformanceConsistency.alternative_realizable
  | .termination, ⟨11,_⟩ => local_proof @PersonalLiquidationConsistency.joint_termination
  | .termination, ⟨12,_⟩ => local_proof @PersonalLiquidationConsistency.joint_termination
  | .termination, ⟨k+13,h⟩ => by change k+13 < 13 at h; omega

abbrev Paragraph := (chapter : Chapter) × Fin (count chapter)

def entry (p : Paragraph) := certificate p.1 p.2

def instanceAt (p : Paragraph) := (entry p).schema.instantiate

/-- Выбор аргументов реестра определяет локальную модель. Дело задаёт
проекции истории, трактовки, исхода и применимость на срезе. -/
def bookPart (p : Paragraph) (args : (entry p).schema.Parameters)
    (inputs : Projection H R (instanceAt p args).History (instanceAt p args).Reading)
    (out : O → (instanceAt p args).Outcome) (active : Assessment H R → Prop) :
    Family.Part H R O :=
  {Family.part (instanceAt p args).model inputs out with applies := active}

/-- Для применения к делу остаются три предметные проверки. Модель параграфа
должна быть экземпляром зарегистрированной теоремы, история должна подходить
для неё, а выбранные исходы должны собираться в единый результат дела. -/
theorem family_of_paragraphs (parts : Paragraph → Family.Part H R O)
    (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop)
    (registered : ∀ p, Specializes (parts p).localModel (entry p).statement)
    (valid : ∀ a, domain a → ∀ p, (parts p).applies a →
      (parts p).localModel.admissible ((parts p).inputs a))
    (lift : ∀ a, domain a →
      ∀ xs : (p : Paragraph) → (parts p).applies a → (parts p).Outcome,
      (∀ p h, Composition.Witness (parts p).localModel ((parts p).inputs a) (xs p h)) →
      ∃ o, possible a o ∧ ∀ p h, (parts p).outcome o = xs p h) :
    JointlyRealizable (Family.model parts domain possible) :=
  Family.joint_of_lift parts domain possible valid
    (fun p => (registered p).realizable (entry p).proved) lift

section Registry
variable (args : (p : Paragraph) → (entry p).schema.Parameters)
    (inputs : (p : Paragraph) → Projection H R (instanceAt p (args p)).History (instanceAt p (args p)).Reading)
    (out : (p : Paragraph) → O → (instanceAt p (args p)).Outcome)
    (active : Paragraph → Assessment H R → Prop)

def book := fun p => bookPart p (args p) (inputs p) (out p) (active p)

theorem book_registered (p : Paragraph) :
    Specializes ((book args inputs out active p).localModel) (entry p).statement :=
  (instanceAt p (args p)).registered

/-- Если на срезе задан общий результат, достаточно проверить его проекции
для применимых параграфов. При выборе локальных исходов достаточно одного
согласованного набора, в том числе при судебном усмотрении. -/
theorem book_joint_iff (domain : Assessment H R → Prop) (possible : Assessment H R → O → Prop) :
    JointlyRealizable (Family.model (book args inputs out active) domain possible) ↔
      ∀ a, domain a →
        ∃ selected : (p : Paragraph) → active p a → (instanceAt p (args p)).Outcome,
          (∀ p hp, Composition.Witness (instanceAt p (args p)).model (inputs p a) (selected p hp)) ∧
          ∃ o, possible a o ∧ ∀ p hp, out p o = selected p hp := by
  constructor
  · intro joint a ha
    obtain ⟨o,w⟩ := joint a ha
    obtain ⟨ok,all⟩ := (Family.witness_iff ..).mp w
    exact ⟨fun p _ => out p o,all,o,ok,fun _ _ => rfl⟩
  · intro select a ha
    obtain ⟨xs,localOk,o,ok,same⟩ := select a ha
    refine ⟨o,(Family.witness_iff ..).mpr ⟨ok,?_⟩⟩
    intro p hp
    change Composition.Witness _ _ (out p o)
    rw [same p hp]
    exact localOk p hp

example : (instanceAt ⟨.performance,17⟩ ⟨3,PUnit.unit⟩).model =
    PluralConsistency.several (n := 3) := rfl
example : (instanceAt ⟨.notion,0⟩ ⟨String,Nat,inferInstanceAs (DecidableEq String),PUnit.unit⟩).model =
    PersonalDefenceConsistency.model String Nat := rfl

end Registry

example : Specializes (ChoiceConsistency.alternative String)
    (entry ⟨.notion,3⟩).statement := .typeArg String .direct

example : Specializes PaymentConsistency.distribution
    (entry ⟨.performance,14⟩).statement := .direct

end Obligations.Audit.Paragraphs
