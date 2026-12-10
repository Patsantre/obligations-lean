import Obligations.TransferredPrincipal
import Obligations.SuretyExtinction
import Obligations.MaintenancePayments
import Obligations.StatutoryDebtAccount

/-! Сарбаш, гл. 6, § 13, с. 334–335. Общий случай ликвидации, специальный
плательщик периодических сумм, поручительство и судьба требований самой
организации. -/
namespace Obligations.Liquidation
open Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Party : Type}
abbrev Key (Party : Type) := Target String Party

inductive RegistryKind where | windingUp | liquidation | inactiveExclusion | reorganization deriving DecidableEq
structure Registry (Party : Type) where
  entity : Party
  id : String
  when : Moment
  kind : RegistryKind
  established : Evidence
  /-- Применимость общего последствия ст. 64.2 при исключении недействующего лица. -/
  ordinaryExclusion : Evidence

inductive Issue where
  | scope | chronology | evidence (id : String) | specialRule
  | book (why : Damages.Issue String) | title (why : ClaimTransfer.Issue)
  | security (why : Surety.EndIssue) | maintenance (why : MaintenancePayments.Issue) | debtor (why : StatutoryDebt.Issue)
  deriving DecidableEq

private def known (id : String) (e : Option Bool) : Except Issue Bool := e.elim (.error (.evidence id)) pure

def Registry.ended (r : Registry Party) (cut asOf : Moment) : Except Issue Bool := do
  if asOf.before cut then throw .chronology
  if cut.before r.when || r.kind == .windingUp || r.kind == .reorganization then return false
  if let .decided true tm := r.established then if tm.before r.when then throw .chronology
  if !(← known r.id (r.established.atTime asOf)) then return false
  if r.kind == .inactiveExclusion then
    if !(← known r.id (r.ordinaryExclusion.atTime asOf)) then throw .specialRule
  return true

/-- Подтверждено отсутствие специального преемства по данному долгу.
До записи о ликвидации расчёты ликвидатора проводятся обычным образом. -/
def Registry.ordinaryDebt [DecidableEq Party] (r : Registry Party) (k : Key Party) (b : Book String Party)
    (noSpecialPayer : Evidence) (cut asOf : Moment) : Except Issue (Book String Party) := do
  if r.entity != k.debtor then throw .scope
  let base := b.throughDate cut
  if !(← r.ended cut asOf) then return base
  if !(← known r.id (noSpecialPayer.atTime asOf)) then throw .specialRule
  let d ← (b.findDuty k).mapError Issue.book
  if r.when.before d.case.schedule.opens then throw .chronology
  let row : Record String Party := ⟨k,r.id,r.when,.whole,r.established,.event (.code "419") noSpecialPayer⟩
  if base.records.any (fun x => x.target == k && x.id == row.id && row != x) then throw (.book (.conflictingEntry r.id))
  return {base with records := (row :: base.records).eraseDups}

def Registry.guarantee [DecidableEq Party] (r : Registry Party) (f : Surety.RecoveryFile String Party)
    (filings : List (Surety.Filing String Party)) (cut asOf : Moment) :
    Except Issue (Surety.CreditorClaims Party) := do
  if r.entity != f.loan.debtor then throw .scope
  let stage := if ← r.ended cut asOf then Surety.EndEvent.debtorLiquidated r.when else .none
  (Surety.creditorClaims f cut.day stage filings).mapError Issue.security

/-- Специальное возложение долга на другое лицо. Платежи до и после
перехода рассчитываются в том же деле главы 4. -/
def Registry.specialDebtor [DecidableEq Party] [DecidableEq Item] (r : Registry Party)
    (c : StatutoryDebt.Case String Party Item) (source : Discharge.Source String)
    (applies : Evidence) (successor : Party) (cut asOf : Moment) (perform : Item → Nat → Act) :
    Except Issue (StatutoryDebt.Balance Party Act) := do
  if c.ref.occurred != r.when || c.ref.event != r.id || c.ref.predecessor != r.entity ||
      successor == r.entity then throw .scope
  let citation ← match source with
    | .code s | .statute s | .legalAct s => pure s
    | .contract _ => throw .specialRule
  let ended ← r.ended cut asOf
  if ended then if !(← known r.id (applies.atTime asOf)) then throw .specialRule
  let e := if ended then r.established else Evidence.decided false asOf
  let file := {c with ground := .otherLaw citation e successor}
  (file.balance cut asOf perform).mapError Issue.debtor

structure PaymentPlan (Party : Type) where
  originalPayer : Party
  beneficiary : Party
  successor : Party
  /-- Закон или иной правовой акт возлагает эти платежи на указанное лицо. -/
  source : Discharge.Source String
  applies : Evidence
  /-- В данном деле преемство охватывает также уже созревшие невыплаченные суммы. -/
  coversArrears : Evidence
  capitalized : Nat
  transferredOn : Option (Moment × Evidence)

structure Paid (Party Bank Place : Type) where
  payer : Party
  recipient : Party
  receipt : MaintenancePayments.Transfer Bank Place
  order : Nat := 24

structure Continuing (Party : Type) where
  payer : Party
  reserveTransferred : Nat
  due : Nat
  claim : Option (Obligation Party Nat)

/-- Пример с одним установленным специальным плательщиком для обеих
периодических выплат. Средства фонда и уже выданные потерпевшему суммы
имеют разное назначение. Проверка банковских зачислений ведётся по дням. -/
def Registry.health [DecidableEq Party] [DecidableEq Bank] (r : Registry Party)
    (plan : PaymentPlan Party) (award : MaintenancePayments.Award Party) (rows : List (Paid Party Bank Place))
    (cut asOf : Moment) : Except Issue (Continuing Party) := do
  if award.payer != r.entity || plan.originalPayer != r.entity || plan.beneficiary != award.recipient ||
      plan.successor == r.entity || plan.successor == award.recipient || award.purpose != .injuryToLifeOrHealth then throw .scope
  let after ← r.ended cut asOf
  if after then
    if plan.source matches .contract _ then throw .specialRule
    if !(← known r.id (plan.applies.atTime asOf)) then throw .specialRule
  let mut received := []
  let mut beforeRegistry := []
  for x in rows do
    let some day := x.receipt.wire.performanceDay | continue
    let stamp := Moment.mk day x.order
    if cut.before stamp then continue
    if x.recipient != award.recipient then throw .scope
    if stamp == r.when && after then throw .chronology
    let expected := if after && r.when.before stamp then plan.successor else r.entity
    if x.payer != expected then throw .scope
    received := x.receipt :: received
    if stamp.before r.when then beforeRegistry := x.receipt :: beforeRegistry
  let wires := received.reverse
  if after then
    let before ← (award.ledgerThrough beforeRegistry.reverse r.when.day).mapError Issue.maintenance
    let p ← (award.remaining before .first r.when.day).mapError Issue.maintenance
    let q ← (award.remaining before .second r.when.day).mapError Issue.maintenance
    if p.principal+q.principal > 0 then
      if !(← known r.id (plan.coversArrears.atTime asOf)) then throw .specialRule
  let ledger ← (award.ledgerThrough wires cut.day).mapError Issue.maintenance
  let first ← (award.remaining ledger .first cut.day).mapError Issue.maintenance
  let second ← (award.remaining ledger .second cut.day).mapError Issue.maintenance
  let owed := first.principal+second.principal
  let mut reserve := 0
  if let some (when,proof) := plan.transferredOn then
    if !cut.before when then if ← known r.id (proof.atTime asOf) then reserve := plan.capitalized
  let payer := if after then plan.successor else r.entity
  return ⟨payer,reserve,owed,Money.paymentDuty payer award.recipient (fun n => n) owed⟩

structure Procedure (Party : Type) where
  target : Key Party
  applicant : Party
  standing : Evidence
  filed : Moment
  /-- Последний день пятилетнего срока рассчитан по календарю дела. -/
  fileBy : Moment
  resources : Evidence
  distributable : Evidence
  appointed : Option (Party × Moment × Evidence) := none
  /-- Состоялось распределение самого требования в полном оставшемся объёме. -/
  allocated : Option (Party × Moment × Evidence) := none

inductive Administration (Party : Type) where
  | unallocated | filed | managed (officer : Party) | allocated (beneficiary : Party)
  deriving DecidableEq

structure Creditors (Party : Type) where
  /-- Требования по одному долгу в объёме, принадлежащем соответствующим кредиторам. -/
  claims : List (Obligation Party Nat)
  undistributed : Nat
  procedure : Administration Party

private def Procedure.stage [DecidableEq Party] (p : Procedure Party) (r : Registry Party) (k : Key Party)
    (cut asOf : Moment) : Except Issue (Administration Party) := do
  if p.target != k then throw .scope
  if p.fileBy.before r.when || p.filed.before r.when then throw .chronology
  if cut.before p.filed || p.fileBy.before p.filed then return .unallocated
  if !(← known r.id (p.standing.atTime asOf)) then return .unallocated
  let some (manager,opens,order) := p.appointed | return .filed
  if opens.before p.filed then throw .chronology
  if cut.before opens then return .filed
  if !(← known r.id (Delay.together [order.atTime asOf,p.resources.atTime asOf,p.distributable.atTime asOf])) then return .filed
  let some (who,when,title) := p.allocated | return .managed manager
  if when.before opens || who == r.entity then throw .scope
  if cut.before when then return .managed manager
  if ← known r.id (title.atTime asOf) then return .allocated who
  return .managed manager

/-- Требование ликвидированного кредитора. Доля, уступленная при его жизни,
обрабатывается главой 4. Остаток самой организации не даёт участнику либо
кредитору личного права взыскания. Для судебного распределения берём одно
установленное право и выплаты его новому обладателю. -/
def Registry.creditors [DecidableEq Party] (r : Registry Party) (p : ClaimTransfer.Principal Party)
    (procedure : Option (Procedure Party)) (afterAllocation : List (ClaimTransfer.Entry String (Party × Nat)))
    (cut asOf : Moment) : Except Issue (Creditors Party) := do
  let k := p.price.target
  if k.creditor != r.entity || !p.chain.base.claim.monetary || !(p.price.subject matches .money _) then throw .scope
  let active ← r.ended cut asOf
  let a := (← (p.chain.atTime cut).mapError Issue.title).account
  let separate := a.holder != r.entity
  let assigned := if separate && a.holder != k.debtor then
    (Money.paymentDuty k.debtor a.holder (fun n => n) a.holderBalance).toList else []
  let retained := if separate then a.retained else a.remaining
  if !active then
    return ⟨assigned ++ (Money.paymentDuty k.debtor r.entity (fun n => n) retained).toList,0,.unallocated⟩
  let before := (← (p.chain.atTime r.when).mapError Issue.title).account
  let opening := if before.holder != r.entity then before.retained else before.remaining
  let f := p.chain.base
  let earlier := {p.chain with base := {f with payments := f.payments.filter (·.time != r.when)}}
  let prev ← ((earlier.atTime r.when).map (fun state =>
    if state.account.holder != r.entity then state.account.retained else state.account.remaining)).mapError Issue.title
  if prev != opening then throw .chronology
  let stages ← (p.chain.transfersAt cut).mapError Issue.title
  if stages.any (fun s => !s.proposal.move.effective.before r.when &&
      (s.proposal.move.fromParty == r.entity || s.proposal.move.toParty == r.entity)) then throw .chronology
  if retained != opening then throw .scope
  for row in ← (f.paymentRows cut).mapError Issue.title do
    if !r.when.before row.time then continue
    let paid := match row.event with
      | .pay x | .paidForDebtor x | .payAllocated x _ | .protectedAtOther _ x _ | .forward _ x => x
    if paid.recipient == r.entity || paid.payer == r.entity then throw .scope
  if retained == 0 then return ⟨assigned,0,.unallocated⟩
  let status ← procedure.elim (pure .unallocated) (fun q => q.stage r k cut asOf)
  let visible := afterAllocation.filter (fun x => x.right == k.duty && !cut.before x.time)
  let .allocated who := status | do
    if !visible.isEmpty then throw .scope
    return ⟨assigned,retained,status⟩
  let some q := procedure | throw .scope
  let some (_,when,_) := q.allocated | throw .scope
  if visible.any (·.time.before when) then throw .chronology
  let rows ← (ClaimTransfer.rowsThrough k.duty when cut visible true).mapError Issue.title
  if rows.any (fun x => x.event.1 != who || p.chain.base.payments.any (·.id == x.id)) then throw .scope
  let sum := rows.foldl (fun n x => n+x.event.2) 0
  let claim := if who == k.debtor then none else Money.paymentDuty k.debtor who (fun n => n) (retained-sum)
  return ⟨assigned ++ claim.toList,0,status⟩

end Obligations.Liquidation
