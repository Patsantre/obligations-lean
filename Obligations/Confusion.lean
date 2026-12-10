import Obligations.TransferredPrincipal
import Obligations.UniversalSuccession
import Obligations.LeaseChange
import Obligations.Surety

/-! Сарбаш, гл. 6, § 7, с. 322–323. Совпадение рассматривается по каждой
обязанности и принадлежащей лицу доле. Юридический момент события
и момент, к которому оно доказано, задаются отдельно. -/
namespace Obligations.Confusion
open Surety (Moment)
open ClaimTransfer (Principal IdentityRule)
open ClaimTransfer.Statutory (Evidence)
variable {Party : Type}

inductive Issue where
  | title (why : ClaimTransfer.Issue) | history (why : Damages.Issue String)
  | surety (why : Surety.Issue) | scope | chronology | evidence | periodAllocation
  deriving DecidableEq

structure Fact where
  effective : Moment
  established : Evidence

private def Fact.occurred (e : Fact) (cut asOf : Moment) : Except Issue Bool := do
  if asOf.before cut then throw .chronology
  if cut.before e.effective then return false
  if let .decided true proof := e.established then
    if proof.before e.effective then throw .chronology
  let some happened := e.established.atTime asOf | throw .evidence
  return happened

/-- Прекращающиеся юридические лица и единый зарегистрированный правопреемник.
При присоединении сама продолжающая организация не включается в predecessors. -/
structure Union (Party : Type) where
  id : String
  form : ClaimTransfer.Statutory.Reorganization
  predecessors : List Party
  successor : Party
  registration : Fact

private def Union.succeeds [DecidableEq Party] (u : Union Party) (who : Party) :=
  if u.predecessors.contains who then u.successor else who

structure Share (Party : Type) where
  debtor : Party
  creditor : Party
  remaining : Nat
  deriving DecidableEq

structure UnionResult (Party : Type) where
  shares : List (Share Party)
  extinguished : Nat
  book : Discharge.Book String Party

inductive PriorEvent where
  | transfer (id : String) | payment (id : String)
  deriving DecidableEq

/-- На дату регистрации для каждой доли берём её действительного держателя
из истории уступок. Третье лицо сохраняет право к правопреемнику должника.
Книга также позволяет исследовать дни до регистрации. -/
def Union.atRegistration [DecidableEq Party] (u : Union Party) (price : Principal Party)
    (asOf : Moment) (rule := IdentityRule.ordinary)
    (provedEarlier : List PriorEvent := []) : Except Issue (UnionResult Party) := do
  let cut := u.registration.effective
  let members := u.predecessors.eraseDups
  if members.contains u.successor || members.isEmpty then throw .scope
  match u.form with
  | .merger => if members.length < 2 then throw .scope
  | .accession => pure ()
  | _ => throw .scope
  let registered ← u.registration.occurred cut asOf
  let (grant,duty) ← (price.snapshot cut).mapError Issue.title
  let state := (← (price.chain.atTime cut).mapError Issue.title).account
  let original := price.price.target
  -- Срез включает операции, совершённые до регистрации. При равенстве
  -- полных временных отметок порядок значимых операций подтверждают отдельно.
  if registered then
    for step in ← (price.chain.transfersAt cut).mapError Issue.title do
      let m := step.proposal.move
      if m.effective == cut && [m.fromParty,m.toParty,m.debtor].any members.contains &&
          !provedEarlier.contains (.transfer step.proposal.id) then throw .chronology
    if [state.holder,original.creditor,original.debtor].any members.contains then
      for row in ← (price.chain.base.paymentRows cut).mapError Issue.title do
        if row.time == cut && !provedEarlier.contains (.payment row.id) then throw .chronology
  let after := fun who => if registered then u.succeeds who else who
  let debtor := after original.debtor
  let portions := match grant with
    | none => [(original.creditor,duty.case.whole)]
    | some g => [(state.holder,g.part),(original.creditor,⟨g.part.hi,duty.case.schedule.units⟩)]
  let mut result : UnionResult Party := ⟨[],0,{duties := [duty]}⟩
  for (holder,part) in portions do
    let creditor := after holder
    let n ← (result.book.remaining original cut asOf (.part part)).mapError Issue.history
    if n == 0 then continue
    if registered && holder != original.debtor && creditor == debtor then
      match rule with
      | .unresolved => throw (.title .merger)
      | .ordinary =>
        let id := "ст. 413/реорганизация/" ++ toString part.lo ++ "/" ++ u.id
        let row : Discharge.Record String Party := ⟨original,id,cut,.part part,u.registration.established,
          .event (.code "ст. 413 ГК РФ") u.registration.established⟩
        result := {result with
          book := {result.book with records := row :: result.book.records},
          extinguished := result.extinguished+n}
        continue
      | _ => pure ()
    result := {result with shares := result.shares ++ [⟨debtor,creditor,n⟩]}
  return result

/-- Одна обращающаяся обеспеченная облигация, один срок погашения номинала.
Для основного долга берётся остаток после всех установленных поступлений.
Для лимита поручительства отмечены платежи из этой выписки, произведённые
именно по поручительству. Цена покупки бумаги её владельцем сюда не входит. -/
structure Bond (Party : Type) where
  principal : Principal Party
  surety : Surety.Terms String Party
  suretyPaymentIds : List String := []

structure BondPosition (Party : Type) where
  owner : Party
  principalBalance : Nat
  /-- Объём уже созревшего требования, покрытого данным поручительством
  с учётом его условий, срока и оставшегося лимита. -/
  coveredDue : Nat
  againstIssuer : Option (Obligation Party Nat)
  againstSurety : Option (Obligation Party Nat)

private def Bond.receipts [DecidableEq Party] (b : Bond Party) (cut : Moment) :
    Except Issue (List (Surety.Receipt String)) := do
  let c := b.principal.chain
  let mut out := []
  for row in ← (c.base.paymentRows cut).mapError Issue.title do
    if !b.suretyPaymentIds.contains row.id then continue
    let .paidForDebtor payment := row.event | throw .scope
    if payment.payer != b.surety.surety || row.time.day < b.surety.effectiveFrom ||
        !b.surety.activeOn row.time.day || !b.surety.covers .principal then throw .scope
    let before := {c with base := {c.base with payments := c.base.payments.filter (fun x =>
      x.id != row.id || x.right != row.right)}}
    let paid ← ((c.atTime row.time).map (fun s => s.account.byPerformance)).mapError Issue.title
    let prior ← ((before.atTime row.time).map (fun s => s.account.byPerformance)).mapError Issue.title
    let amount := paid-prior
    if (b.surety.remainingLimit row.time.day out).any (· < amount) then throw .scope
    out := ⟨row.right,row.time.day,.principal,amount,some b.surety.id⟩ :: out
  return out

def Bond.atTime [DecidableEq Party] (b : Bond Party) (cut : Moment) (demand : Surety.DemandFacts := {}) :
    Except Issue (BondPosition Party) := do
  let p := b.principal
  let right := p.chain.base.claim
  let t := b.surety
  if !right.monetary || !(right.item matches .money _) || !(t.scope matches .specified _) || !t.selects right.id right.debtor right.creditor then throw .scope
  if t.debtor != right.debtor || t.creditor != right.creditor then throw .scope
  let a := (← (p.chain.atTime cut).mapError Issue.title).account
  if a.splitAtTransfer then throw .scope
  let due := if p.dueDay < cut.day then a.holderBalance else 0
  let debt : Surety.Debt String Party := {
    id := right.id,debtor := right.debtor,creditor := right.creditor,
    overduePrincipal := due,demand}
  let covered ← (t.amount cut.day [debt] (← b.receipts cut)).mapError Issue.surety
  let issuer := if a.holder == right.debtor then none else Money.paymentDuty right.debtor a.holder id due
  let security := if a.holder == t.surety || a.holder == right.debtor then none
    else Money.paymentDuty t.surety a.holder id covered
  return ⟨a.holder,a.holderBalance,covered,issuer,security⟩

/-- Отдельный договор продажи частного здания/помещения, уже находящегося
у арендатора. Обе даты относятся к юридически действительной продаже.
Согласованный иной момент окончания платы не может пережить переход титула. -/
structure TenantSale (Party : Type) where
  leaseId : String
  premises : String
  sale : Sale Party String
  signed : Fact
  registered : Option Fact := none
  agreedStop : Option Moment := none

def TenantSale.rentForDay [DecidableEq Party] (s : TenantSale Party) (lease : LeaseChange.Lease Party)
    (item : String) (n : UnilateralExercise.Notice lease.agreement) (day payableOn : Nat)
    (inOrder : day ≤ payableOn) (cut asOf : Moment) (paid := 0) :
    Except Issue (Option (Obligation Party Nat)) := do
  if s.leaseId != lease.agreement.reference || item != s.premises || s.sale.item != item ||
      s.sale.buyer != lease.agreement.addressee || s.sale.seller != lease.agreement.actor then throw .scope
  if asOf.before cut then throw .chronology
  let gross := lease.collectible n ⟨day,payableOn,inOrder⟩ cut.day
  let charge := Money.paymentDuty s.sale.buyer s.sale.seller id (gross-paid)
  if charge.isNone || cut.before s.signed.effective then return charge
  -- Для этого законченного дня позднейшие события вывода не меняют.
  if day < s.signed.effective.day then return charge
  unless ← s.signed.occurred cut asOf do return charge
  let mut stop := s.agreedStop.getD s.signed.effective
  if stop.before s.signed.effective then throw .chronology
  if let some r := s.registered then
    if r.effective.before s.signed.effective then throw .chronology
    if r.effective.before stop && r.effective.day ≤ day && (← r.occurred cut asOf) then stop := r.effective
  if day < stop.day || cut.before stop then return charge
  if stop.day == day && stop.withinDay > 0 then throw .periodAllocation
  return none

end Obligations.Confusion
