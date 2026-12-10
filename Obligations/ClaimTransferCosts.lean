import Obligations.ClaimTransferPayment
import Obligations.PluralObligation

namespace Obligations.ClaimTransfer
open Surety (Moment)
open PluralObligation (Exposure)
variable {Key Party Item : Type}

inductive CostBasis where | article382 | plenum18 | outsideParagraph deriving DecidableEq
inductive CostEvent (Key Party : Type) where
  /-- Установлены фактические затраты и расходы на такое же исполнение без
  уступки. Обе суммы выражены в одной указанной денежной единице. -/
  | incurred (byParty : Party) (currency : Key) (actual ordinary : Nat) (necessary causedByMove : Bool)
  | reimbursed (byParty toParty : Party) (currency : Key) (amount : Nat)
  deriving DecidableEq

structure Costs (Key Party : Type) where
  currency : Key
  debtorIsIndividual : Bool
  applyPlenum18 : Bool := false
  specialSecuritiesRule : Bool := false
  entries : List (Entry Key (CostEvent Key Party)) := []
  /-- Подтверждённые целевые авансы по этой уступке в указанной валюте на начало выписки. -/
  fromOldAtOpening : Nat := 0
  fromNewAtOpening : Nat := 0

structure CostBalance where
  basis : CostBasis
  necessaryIncrease : Nat
  fromOld : Nat
  fromNew : Nat
  deriving DecidableEq

def CostBalance.solidary (b : CostBalance) : PluralObligation.Account (Exposure.solidaryDebtors (n := 2) (face := b.necessaryIncrease)) :=
  let a := PluralObligation.Account.start (Exposure.solidaryDebtors (n := 2) (face := b.necessaryIncrease))
  (a.post 0 b.fromOld).post 1 b.fromNew

/-- Требование должника к каждому из кредиторов ограничено одним общим остатком. -/
def CostBalance.claim [DecidableEq Party] (b : CostBalance) (c : Claim Key Party Item)
    (p : Proposal Key Party) (respondent : Party) (pay : Nat → Act) :=
  if respondent = c.creditor || respondent = p.move.toParty then
    Money.paymentDuty respondent c.debtor pay b.solidary.remaining
  else none

def CostBalance.excess (b : CostBalance) := b.fromOld+b.fromNew-b.necessaryIncrease

/-- Сальдо издержек рассчитывается отдельно от исполнения основного требования.
Возмещения и целевые авансы могут быть внесены любым из солидарных должников. -/
def Costs.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (costs : Costs Key Party)
    (file : File Key Party Item) (cut : Moment) : Except Issue CostBalance := do
  let p := file.proposal
  let empty := CostBalance.mk .outsideParagraph 0 0 0
  if cut.before file.opening then throw .chronology
  if file.completeThrough.before cut then throw .incompleteHistory
  if cut.before p.move.effective then return empty
  let transition ← file.onTransfer
  if !transition.finding.passes then return empty
  if let .byLaw .. := p.route then return empty
  if costs.specialSecuritiesRule then throw .specialLaw
  if p.consented then return empty
  let basis := if costs.debtorIsIndividual then CostBasis.article382
               else if costs.applyPlenum18 then .plenum18 else .outsideParagraph
  if basis = .outsideParagraph then return empty
  let mut b := {empty with basis,fromOld := costs.fromOldAtOpening,fromNew := costs.fromNewAtOpening}
  for r in ← rowsThrough p.id file.opening cut costs.entries file.opensBeforeEntries do
    match r.event with
    | .incurred who currency actual ordinary necessary caused =>
      if who = file.claim.debtor && currency = costs.currency && necessary && caused then
        b := {b with necessaryIncrease := b.necessaryIncrease+(actual-ordinary)}
    | .reimbursed who dest currency amount =>
      if dest != file.claim.debtor || currency != costs.currency then throw .wrongReceipt
      if who = p.move.fromParty then b := {b with fromOld := b.fromOld+amount}
      else if who = p.move.toParty then b := {b with fromNew := b.fromNew+amount}
      else throw .wrongReceipt
  return b

end Obligations.ClaimTransfer
