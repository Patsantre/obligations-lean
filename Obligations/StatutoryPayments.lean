import Obligations.StatutoryTransfer
import Obligations.SuretySubrogation
import Obligations.ThirdPartyPayment

namespace Obligations.ClaimTransfer.Statutory
open Surety (Moment)
variable {Key Party Item Goods : Type}

structure Policy (Key Party : Type) where
  id : Key
  right : Key
  /-- Лицо, которому принадлежало требование к ответственному за ущерб. -/
  beneficiary : Party
  insurer : Party
  responsible : Party
  propertyInsurance : Bool
  coversThisLoss : Bool
  excludesSubrogation : Bool := false
  intentionalHarm : Bool := false

def fromPolicy [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item) (policy : Policy Key Party)
    (receipts : Receipts Key Party Item) : Except Problem (Case Key Party Item) := do
  let m := f.proposal.move
  if m.right != policy.right || m.debtor != policy.responsible || m.fromParty != policy.beneficiary ||
      m.toParty != policy.insurer || !f.claim.monetary then throw .wrongInstrument
  let kind := Funding.insurance policy.propertyInsurance policy.coversThisLoss policy.excludesSubrogation policy.intentionalHarm
  return ⟨f,.performance kind policy.id,receipts,[]⟩

structure Pledge (Key Party : Type) where
  instrument : Key
  securedDebt : Key
  debtor : Party
  creditor : Party
  owner : Party
  securesThisDebt : Bool

def fromPledge [DecidableEq Key] [DecidableEq Party] (f : File Key Party Item) (pledge : Pledge Key Party)
    (receipts : Receipts Key Party Item) : Except Problem (Case Key Party Item) := do
  let m := f.proposal.move
  if m.right != pledge.securedDebt || m.debtor != pledge.debtor || m.fromParty != pledge.creditor ||
      m.toParty != pledge.owner then throw .wrongInstrument
  return ⟨f,.performance (.thirdPartyPledger pledge.securesThisDebt) pledge.instrument,receipts,[]⟩

private def oneCredit (f : File Key Party Item) (instrument : Key) (gross principal : Nat) : Receipts Key Party Item :=
  let p := f.proposal
  let m := p.move
  ⟨[⟨p.id,p.id,m.right,instrument,m.toParty,m.fromParty,f.claim.item,m.effective,gross,some principal⟩],some m.effective,none⟩

/-- Журнал § 10 главы 3 содержит принятые исполнения с распределением по
составляющим и указанием поручительства. Записи по одному поручительству
за день объединяются, когда для них установлена общая расчётная отметка.
Иные операции этого дня должны уже учитываться в начальном остатке транша. -/
def fromSurety [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (book : Surety.RecoveryFile Key Party) : Except Problem (Case Key Party Item) := do
  let m := f.proposal.move
  let s := book.terms
  let day := m.effective.day
  if !f.claim.monetary || m.right != book.loan.id || m.debtor != book.loan.debtor ||
      m.fromParty != book.loan.creditor || m.toParty != s.surety then throw .wrongInstrument
  s.check |>.mapError Problem.surety
  if !s.selects m.right m.debtor m.fromParty then throw .wrongInstrument
  let selected := fun (r : Surety.Receipt Key) => r.debt == m.right && r.under == some s.id
  let tranche := fun r => selected r && r.day == day
  let gross := Surety.received book.journal day tranche
  let principal := Surety.received book.journal day (fun r => tranche r && r.part == .principal)
  if gross > 0 then
    if day < s.effectiveFrom || !s.activeOn day ||
        book.journal.any (fun r => tranche r && r.amount > 0 && !s.covers r.part) then throw .wrongInstrument
    if s.totalPaymentLimit.any (fun ceiling =>
        ceiling < Surety.received book.journal day (fun r => r.under == some s.id)) then throw .allocation
    let before := Surety.postedInstallments book.loan (book.journal.filter (fun r => !tranche r))
    let position := Security.loanPosition before book.status book.calendar day
    if position.balance != (← priorPrincipal f) then throw .differentRight
    if principal > position.balance then throw .allocation
  return ⟨f,.performance (.surety true) s.id,oneCredit f s.id gross principal,[]⟩

/-- Фактическое зачисление по § 7 главы 2. Суммы исходной продажи и
выписки об уступке выражены в копейках. Возложенное исполнение на особом
внутреннем основании отсылает к соглашению плательщика и должника. -/
def fromThirdPayment [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    {sales : PaymentAllocation.Sales Key Party Goods} {tender : RecipientPayment.Tender sales}
    (f : File Key Party Item) (p : ThirdPartyPayment.ThirdPayment tender) : Except Problem (Case Key Party Item) := do
  let m := f.proposal.move
  let id := (sales.contract tender.contract).id
  if !f.claim.monetary || m.right != id || m.debtor != sales.buyer || m.fromParty != sales.seller ||
      m.toParty != p.payer then throw .differentRight
  let statutory := match p.internalBasis with | .statutoryTransfer => true | .governedByAgreement | .noStatutoryClaim => false
  let noPayment : Case Key Party Item := ⟨f,.performance (.thirdParty statutory) id,oneCredit f id 0 0,[]⟩
  let some receipt := p.file.handover.creditEvent | return noPayment
  if receipt.day != m.effective.day then return noPayment
  let (result,_) ← (p.positionAt receipt.day).mapError Problem.sale
  let before := (p.file.opening.debt tender.contract).principal
  if before != (← priorPrincipal f) then throw .differentRight
  let n := before - (result.after.debt tender.contract).principal
  return {noPayment with receipts := oneCredit f id receipt.amount n}

/-- Выручка, относительно которой уже установлено преимущество оставшейся
части первоначального кредитора (ст. 313 п. 5, а для поручителя также
правила из главы 3). Отдельный долг по иному основанию сюда не входит. -/
def Case.distributeProceeds [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (c : Case Key Party Item)
    (cut asOf : Moment) (proceeds : Nat) : Except Problem Surety.Distribution := do
  match c.basis with
  | .performance (.surety true) _ | .performance (.thirdParty true) _ | .performance (.thirdPartyPledger true) _ => pure ()
  | _ => throw .legalBasis
  let s ← c.atTime cut asOf
  let b : Surety.Balances := ⟨if s.finding.passes then s.retained else s.remaining,
    if s.finding.passes then s.holderBalance else 0⟩
  (b.distribute proceeds).mapError (fun _ => Problem.allocation)

end Obligations.ClaimTransfer.Statutory
