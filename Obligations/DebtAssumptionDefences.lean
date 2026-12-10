import Obligations.AssumptionSettlement
import Obligations.SolidaryRecourse

/-! Сарбаш, гл. 4, § 13, с. 243–245. Возражения, вытекающие из самого
долга, и распоряжение самостоятельным встречным требованием. -/
namespace Obligations.DebtAssumption
open Surety (Moment)
variable {Key Party Item Act : Type}

inductive Basis (Party : Type) where
  | common
  /-- Основание этого участника против требования из исходного обязательства. -/
  | individual (party : Party)
  | unpaidForAssumption | commercialGift

structure Objection (Key Party : Type) where
  contract : Key
  debt : Key
  creditor : Party
  arose : Moment
  basis : Basis Party

/-- Допустимый источник возражения по ст. 392 и п. 28 Пленума № 54.
Наличие основания и его денежные последствия устанавливаются отдельно. -/
def File.canInvoke [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (who : Party) (g : Objection Key Party) (cut asOf : Moment) : Except Problem Bool := do
  let (_,d) ← f.atTime cut asOf
  let r := f.agreement.ref
  if g.contract != r.contract || g.debt != r.debt || g.creditor != r.creditor || cut.before g.arose then return false
  let old := who == r.original && d.mode.owesOriginal
  let incoming := who == r.incoming && d.mode.owesIncoming
  if !old && !incoming then return false
  match g.basis with
  | .common => return true
  | .individual party =>
    return party == who || (incoming && party == r.original && d.effective.any (fun start => g.arose.before start))
  | .unpaidForAssumption | .commercialGift => return false

/-- Полная первоначальная цена отделимой поставки. Каждая строка поставки
удостоверяет принятое количество по данному требованию об оплате. -/
structure PriceEvidence (Key Party Item Act : Type) where
  contract : Key
  debt : Key
  currency : Item
  exchange : ReciprocalPerformance.Exchange Party Act
  terms : ReciprocalPerformance.Terms
  delivered : List (ClaimTransfer.Entry Key Nat)

/-- Для иска о просроченной цене используем ту же встречную поставку, что в
гл. 2–3. Оплата читается исключительно из общей выписки по долгу. Расчёт
открывается на полной цене у поставщика до платежей по этому договору. -/
def File.priceClaims [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (p : PriceEvidence Key Party Item Act) (cut asOf : Moment) (pleaded : Bool)
    (demand : Option (PrimaryDemand Key Party) := none) : Except Problem (Claims Party Act) := do
  let r := f.agreement.ref
  let sale := p.exchange
  if p.contract != r.contract || p.debt != r.debt || p.currency != f.debt.claim.item ||
      sale.provider != r.creditor || sale.customer != r.original || !f.debt.claim.monetary ||
      !f.debt.includeOpening || sale.total .customer != f.debt.claim.quantity then throw .wrongDebt
  let deliveries ← (ClaimTransfer.rowsThrough r.debt ⟨0,0⟩ cut p.delivered true).mapError Problem.ledger
  let (state,_) ← f.atTime cut asOf
  let journal : ReciprocalPerformance.Journal := deliveries.map (fun e => ⟨.provider,e.time.day,e.event⟩) ++
    state.credited.map (fun (time,amount) => ⟨.customer,time.day,amount⟩)
  let (debt,hearing) ← (Surety.saleDispute sale r.debt p.terms journal cut.day pleaded).mapError Problem.exchange
  f.claims cut asOf (fun _ n => sale.pay n) demand (some (debt.overduePrincipal-hearing.suspendedPrice))

inductive SetoffStanding where
  | notADebtor | belongsToAnother | notReciprocal | ownClaim
  deriving DecidableEq

structure SetoffReview where
  standing : SetoffStanding
  principalLeft : Nat
  counterLeft : Nat
  deriving DecidableEq

/-- Срез непосредственно перед одним зачётом. Вторая выписка удостоверяет
принадлежность и непогашенный остаток встречного денежного требования на
ту же дату. effectEstablished означает, что для заявленной суммы уже
установлены заявление, его доставка и остальные условия действия зачёта к
проверяемому моменту. Само право заявителя ничего не списывает. -/
def File.setoff [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (f : File Key Party Item)
    (who : Party) (counter : ClaimTransfer.Claim Key Party Item) (declared : Nat) (effectEstablished : Bool)
    (cut asOf : Moment) : Except Problem SetoffReview := do
  let (s,d) ← f.atTime cut asOf
  let r := f.agreement.ref
  let old := who == r.original && d.mode.owesOriginal
  let incoming := who == r.incoming && d.mode.owesIncoming
  let standing := if !old && !incoming then SetoffStanding.notADebtor
    else if counter.creditor != who then .belongsToAnother
    else if counter.debtor != r.creditor || counter.id == r.debt || counter.item != f.debt.claim.item ||
        !counter.monetary || !f.debt.claim.monetary then .notReciprocal
    else .ownClaim
  if standing != .ownClaim || !effectEstablished then return ⟨standing,s.account.remaining,counter.quantity⟩
  let amount := min counter.quantity declared
  let (after,unused) := PluralObligation.Recourse.effectiveSetoff s.account (if incoming then 1 else 0) amount
  return ⟨standing,after.remaining,counter.quantity-amount+unused⟩

end Obligations.DebtAssumption
