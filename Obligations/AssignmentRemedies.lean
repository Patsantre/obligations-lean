import Obligations.CessionAdmission
import Obligations.PenaltyJudgment
import Obligations.UnilateralExercise

/-! Последствия одной уступки для отношений должника с прежним кредитором. -/
namespace Obligations.ClaimTransfer.Admission
open Surety (Moment)
variable {Key Party Item Act : Type}

structure LossAssessment (Key Party : Type) where
  deal : Key
  move : IndependentGuarantee.Cession.Move Key Party
  currency : Key
  /-- Дата, на которую установлены убытки и размер взыскания по тому же нарушению. -/
  effective : Moment
  proven : Nat
  includedInNecessaryCosts : Nat := 0
  penalty : Penalty.Decision := ⟨0,0,0⟩
  rule : Penalty.DamagesRule := .offset

structure Relief where
  necessary : CostBalance
  compensation : Penalty.Compensation
  /-- При наступившем сроке осталось исполнение новому кредитору, которое должник вправе задержать. -/
  maySuspend : Bool
  deriving DecidableEq

/-- Обе суммы выражены в currency. Убытки по нарушению договорного условия
считаются после исключения тех же расходов из доказанной общей потери. -/
def Case.reliefAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut : Moment) (currency : Key) (loss : Option (LossAssessment Key Party)) : Except Problem Relief := do
  let f ← c.fileThrough cut cut
  let mut costs := CostBalance.mk .outsideParagraph 0 0 0
  if let some evidence := c.costs then
    if evidence.currency != currency then throw .costEvidence
    costs ← (evidence.atTime f cut).mapError Problem.core
  let suspension ← if costs.solidary.remaining = 0 then pure false else do
    let s ← (f.atTime cut).mapError Problem.core
    pure (s.finding.passes && s.holderBalance > 0)
  let empty := Relief.mk costs ⟨0,0⟩ suspension
  let some x := loss | return empty
  if x.deal != f.proposal.id || x.move != f.proposal.move || x.currency != currency then throw .costEvidence
  if cut.before f.proposal.move.effective || cut.before x.effective || !f.proposal.route.established then return empty
  if x.effective.before f.proposal.move.effective then throw (.core .chronology)
  if (← f.onTransfer |>.mapError Problem.core).finding matches
      .wrongRight | .personal | .defectiveForm _ | .lawProhibits | .noExistingBalance | .noShareTransferred | .noEvent then return empty
  if !(← c.review cut).covenantBroken then return empty
  if x.includedInNecessaryCosts > min x.proven costs.necessaryIncrease ||
      x.penalty.awarded > x.penalty.after404 || x.penalty.after404 > x.penalty.accrued then throw .costEvidence
  return {empty with compensation := x.penalty.compensation x.rule (x.proven-x.includedInNecessaryCosts)}

def Relief.againstAssignor (r : Relief) (p : Proposal Key Party) (pay : Nat → Act) (alreadySatisfied := 0) :=
  Money.paymentDuty p.move.fromParty p.move.debtor pay
    (r.compensation.penalty+r.compensation.damages-alreadySatisfied)

/-- Отдельно согласованный и допустимый отказ вследствие именно этой уступки.
Установленные предпосылки и доставка заявления проверяются по гл. 2, § 4. -/
def Case.withdrawn [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut delivered : Moment) (underlying : Key) (agreement : UnilateralExercise.Agreement Party Unit)
    (notice : UnilateralExercise.Notice agreement) : Except Problem Bool := do
  let f ← c.fileThrough cut cut
  let p := f.proposal
  if cut.before p.move.effective || underlying != f.claim.id || agreement.actor != p.move.debtor ||
      agreement.addressee != p.move.fromParty || !p.route.established then return false
  if ((← f.onTransfer |>.mapError Problem.core).finding matches
      .wrongRight | .personal | .defectiveForm _ | .lawProhibits | .noExistingBalance | .noShareTransferred | .noEvent) then return false
  if !(← c.review cut).covenantBroken || agreement.origin () != some .contract then return false
  let some day := notice.delivery.day | return false
  if day != delivered.day || delivered.before p.move.effective || cut.before delivered then return false
  return agreement.inEffect notice cut.day

end Obligations.ClaimTransfer.Admission
