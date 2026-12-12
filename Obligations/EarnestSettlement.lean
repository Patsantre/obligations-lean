import Obligations.EarnestMoney
import Obligations.PenaltyJudgment
import Obligations.CurrencyClause

/-! Сарбаш, гл. 3, § 26, с. 201–203. Денежные последствия по ст. 381.
Сумма возврата, удовлетворённая удержанием санкция и доказанные убытки
учитываются по разным основаниям в выписке из § 25. -/
namespace Obligations.EarnestMoney.Settlement
open Surety (Moment)
variable {Key Party Item : Type}

inductive Cause (Party : Type) where
  | agreement | impossibility416 | delay | nonperformance (responsible : Option Party)
  deriving DecidableEq

structure Incident (Key Party : Type) where
  contract : Key
  atTime : Moment
  cause : Cause Party

/-- Для уже начавшегося исполнения стороны или суд установили сумму,
сохранившуюся в оплате полученного, и часть задатка, обеспечивавшую
неисполненное. Остальное подлежит возврату; автоматической пропорции нет. -/
structure Division where
  keptAsPrice : Nat
  secured : Nat
  deriving DecidableEq

inductive Measure where
  | ordinary | waived | factor (rate : CurrencyClause.Rate) (rounding := CurrencyClause.Rounding.exact)
  deriving DecidableEq

inductive LossRule where | offset | cumulative | exclusive deriving DecidableEq
inductive OffsetBasis where | deposit | awardedSanction deriving DecidableEq

structure Terms where
  onGiver : Measure := .ordinary
  onTaker : Measure := .ordinary
  losses : LossRule := .offset

structure Review where
  decidedAt : Moment
  findings : Penalty.Findings
  award333 : Option Nat := none
  contribution : Option Penalty.Contribution404 := none

structure Facts where
  /-- Положительный или отрицательный вывод об ином основном исполнении,
  не отражённом в выписке и записи о передаче вещи. -/
  otherPerformanceStarted : Option Bool := none
  division : Option Division := none
  /-- Применимые к этому нарушению заранее согласованные самостоятельные условия. -/
  terms : Terms := {}
  /-- true — отсутствие умысла доказано, false — умысел установлен или
  отсутствие умысла не доказано в суде; none — вопрос ещё открыт. -/
  absenceOfIntent : Option Bool := none
  /-- Размер заявленных и доказанных убытков потерпевшего именно от данного
  неисполнения на дату оценки. Ноль допустим, в т. ч. если убытки не заявлены. -/
  provedLoss : Nat := 0
  /-- Если санкция и задаток различаются, какая сумма идёт в зачёт убытков
  по применимому договорному условию или судебной оценке. -/
  offsetBasis : Option OffsetBasis := none
  /-- Согласованное уменьшение задатка до нарушения либо уже состоявшаяся
  выплата в счёт возврата при сохранённой базе санкции. -/
  priorRefund : Option PriorRefund := none
  review : Option Review := none

inductive Issue where
  | source (why : EarnestMoney.Issue) | caseMismatch | chronology | paymentPurpose
  | started | division | responsibility | limitation | rounding | offsetBasis | priorRefund
  | reduction (why : Penalty.ReviewIssue)
  deriving DecidableEq

private def Measure.amount (m : Measure) (base : Nat) : Except Issue Nat :=
  match m with
  | .ordinary => .ok base
  | .waived => .ok 0
  | .factor rate rounding => (rate.quote base rounding).mapError fun _ => .rounding

/-- Если оговорка действительно уменьшает ответственность, её действие
зависит от п. 4 ст. 401. Остальные самостоятельные условия сохраняются. -/
private def limit (ordinary agreed : Nat) (absence : Option Bool) : Except Issue Nat :=
  if agreed ≥ ordinary then .ok agreed else match absence with
    | some true => .ok agreed
    | some false => .ok ordinary
    | none => .error .limitation

private def sanctionDecision (facts : Facts) (giverBroke : Bool) (base : Nat) (now : Moment) :
    Except Issue Penalty.Decision := do
  let measure := if giverBroke then facts.terms.onGiver else facts.terms.onTaker
  let nominal ← limit base (← measure.amount base) facts.absenceOfIntent
  let mut decision : Penalty.Decision := ⟨nominal,nominal,nominal⟩
  if let some review := facts.review.filter (fun r => !now.before r.decidedAt) then
    let origin := if nominal = base then Penalty.Origin.statute else
      if nominal > base then .increasedStatute else .contract
    decision ← (Penalty.decideAmount ⟨origin,nominal⟩ review.contribution review.findings review.award333).mapError Issue.reduction
  return decision

private def additionalLoss (facts : Facts) (base : Nat) (decision : Penalty.Decision) : Except Issue Nat := do
  if facts.terms.losses = .cumulative then return (decision.compensation .cumulative facts.provedLoss).damages
  if facts.terms.losses = .exclusive && facts.absenceOfIntent = some true then
    return 0
  let onAward := decision.compensation .offset facts.provedLoss
  let onDeposit := facts.provedLoss - base
  let loss ← match facts.offsetBasis with
    | some .deposit => pure onDeposit
    | some .awardedSanction => pure onAward.damages
    | none => if onAward.damages = onDeposit then pure onDeposit else throw .offsetBasis
  if facts.terms.losses = .exclusive then return ← limit loss 0 facts.absenceOfIntent
  return loss

structure Distribution where
  retainedAsSanction : Nat
  returnCapital : Nat
  additionalSanction : Nat
  deriving DecidableEq

def distribute (giverBroke : Bool) (cashToSettle secured sanction : Nat) :
    Distribution :=
  let retained := if giverBroke then min cashToSettle (min secured sanction) else 0
  ⟨retained,cashToSettle-retained,sanction-retained⟩

theorem capitalAccounted (side : Bool) (capital secured sanction : Nat) :
    let d := distribute side capital secured sanction
    d.retainedAsSanction + d.returnCapital = capital := by
  cases side <;> simp [distribute] <;> omega

/-- После возврата исходных денег экономическая санкция одинакова для обеих
сторон. При зачётных убытках компенсация равна большему из задатка и потери. -/
theorem ordinarySymmetry (deposit loss : Nat) (giverBroke : Bool) :
    let award := (Penalty.Decision.mk deposit deposit deposit).compensation .offset loss
    let d := distribute giverBroke deposit deposit award.penalty
    d.retainedAsSanction + d.additionalSanction + award.damages = max deposit loss := by
  cases giverBroke <;> simp [distribute,Penalty.Decision.compensation] <;> omega

/-- По каждому основанию видны встречные стороны, начисление и фактическая
выплата. Переплата сохраняется для отдельной правовой оценки. -/
structure Line (Party : Type) (Amount : Type := Nat) where
  debtor : Party
  creditor : Party
  gross : Amount
  received : Nat

/-- Денежная обязанность в непогашенной сумме. Начало просрочки по ней
определяется отдельно с учётом срока возврата или уплаты. -/
def Line.due (l : Line Party) := Money.paymentDuty l.debtor l.creditor id (l.gross-l.received)
def Line.excess (l : Line Party) := l.received-l.gross

def Line.determined (l : Line Party (Except Issue Nat)) : Except Issue (Line Party) :=
  l.gross.map fun n => ⟨l.debtor,l.creditor,n,l.received⟩

structure Account (Party : Type) where
  originalEarnest : Nat
  keptAsPrice : Nat
  retainedAsSanction : Nat
  /-- Выдача под тем же обозначением позднее прекращения. Её основание
  устанавливается отдельно от уже возникшей ответственности. -/
  laterTransfers : Nat
  /-- Обычные платежи цены после события. Основание их удержания или возврата
  определяется отдельно от расчёта по задатку. -/
  laterPricePayments : Nat
  capital : Line Party
  sanction : Line Party
  damages : Line Party (Except Issue Nat)

inductive Closeout (Party : Type) where
  | outside381 (kind : Kind)
  | notBound (party : Party)
  | settled (account : Account Party)

inductive Outcome (Key Party : Type) where
  | performing (account : SaleAccount Key Party)
  /-- Обещание заключить сделку исполнено. Последствия дальнейшей судьбы
  самой продажи здесь не предрешаются. -/
  | promiseKept (main : Key) (signed : Moment)
  | closed (result : Closeout Party)

private def divisionAt (amount : Nat) (facts : Facts) :
    Except Issue Division := do
  if let some share := facts.division then
    if share.keptAsPrice + share.secured > amount then throw .division
    if facts.otherPerformanceStarted = some false &&
        (share.keptAsPrice != 0 || share.secured != amount) then throw .division
    return share
  if facts.otherPerformanceStarted = some true then throw .division
  if facts.otherPerformanceStarted.isNone then throw .started
  return ⟨0,amount⟩

private def paidLine {Amount : Type} [DecidableEq Party] (rows : List (Payment Key Party)) (kind : Posting)
    (debtor creditor : Party) (gross : Amount) (atTime : Moment) : Except Issue (Line Party Amount) := do
  let mut paid := 0
  for r in rows do
    if r.posting = kind && r.amount > 0 then
      if r.payer != debtor || r.recipient != creditor || r.atTime = atTime ||
          (kind != .refundOfEarnest && r.atTime.before atTime) then throw .paymentPurpose
      paid := paid+r.amount
  return ⟨debtor,creditor,gross,paid⟩

private def priorReturns (rows issued : List (Payment Key Party)) (time : Moment) : Except Issue Nat := do
  let early := rows.filter fun r => r.posting = .refundOfEarnest && r.atTime.before time && r.amount > 0
  if !withinIssued early issued then throw .paymentPurpose
  return early.foldl (fun n x => n+x.amount) 0

/-- Расчёт для любого обеспеченного договорного обязательства. Для оказания
услуги, например, дату её полного исполнения и наличие частичного исполнения
устанавливают из дела. none означает отсутствие наступившего основания ст. 381. -/
def closeContract [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (e : Incident Key Party) (facts : Facts) (now : Moment) (completedAt : Option Moment := none) :
    Except Issue (Option (Closeout Party)) := do
  if e.contract != f.contract then throw .caseMismatch
  if now.before e.atTime || e.cause = .delay then return none
  if let some doneAt := completedAt.filter (fun t => !now.before t) then
    if doneAt.before e.atTime then return none
    throw .chronology
  let book ← (f.book now).mapError Issue.source
  let rows := book.filter fun r => r.contract = f.contract && r.cash = f.cash
  let issues := f.issued rows
  let priceRows := rows.filter fun r => f.purpose = .price && r.posting = .ordinaryPrice &&
    r.payer = f.giver && r.recipient = f.taker && r.amount > 0
  if (issues ++ priceRows).any (fun r => r.atTime = e.atTime) then throw .chronology
  let q ← (f.assessThrough e.atTime now).mapError Issue.source
  let some security := q.security | return some (.outside381 q.kind)
  let mut giverBroke := false
  if let .nonperformance party := e.cause then
    let some responsible := party | throw .responsibility
    if responsible != f.giver && responsible != f.taker then throw .caseMismatch
    if !security.covers responsible then return some (.notBound responsible)
    giverBroke := responsible == f.giver
  let prior ← priorReturns rows issues e.atTime
  let mut base := q.paid
  if prior > 0 then
    if facts.priorRefund = some .reducesEarnest then base := q.paid-prior
    else if let .nonperformance _ := e.cause then
      if facts.priorRefund.isNone then throw .priorRefund
  let share ← divisionAt base facts
  if prior + share.keptAsPrice > q.paid then throw .division
  let (sanctionAmount,loss) ← match e.cause with
    | .nonperformance _ => do
      if facts.review.any (fun r => r.decidedAt.before e.atTime) then throw .chronology
      let decision ← sanctionDecision facts giverBroke share.secured now
      pure (decision.awarded,additionalLoss facts share.secured decision)
    | _ => pure (0,Except.ok 0)
  let d := distribute giverBroke (q.paid-share.keptAsPrice-prior) share.secured sanctionAmount
  let (debtor,creditor) := if giverBroke then (f.giver,f.taker) else (f.taker,f.giver)
  let later := issues.foldl (fun n r => if e.atTime.before r.atTime then n+r.amount else n) 0
  let laterPrice := priceRows.foldl (fun n r => if e.atTime.before r.atTime then n+r.amount else n) 0
  let capital ← paidLine rows .refundOfEarnest f.taker f.giver (d.returnCapital+prior) e.atTime
  let sanction ← paidLine rows (.earnestSanction e.atTime) debtor creditor d.additionalSanction e.atTime
  let damages ← paidLine rows (.damagesForNonperformance e.atTime) debtor creditor loss e.atTime
  return some (.settled ⟨q.paid,share.keptAsPrice,d.retainedAsSanction,later,laterPrice,capital,sanction,damages⟩)

/-- При квалификации платежа как аванса заключительный расчёт по тому
же журналу и на ту же дату выводит его из режима санкции по задатку. -/
theorem advanceOutside381 [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (e : Incident Key Party) (facts : Facts) (now : Moment) (rows : List (Payment Key Party))
    (paid : Nat) (positive : 0 < paid) (purpose : f.purpose = .price) (parties : f.giver ≠ f.taker)
    (contract : e.contract = f.contract) (past : now.before e.atTime = false) (finalBreach : e.cause ≠ .delay)
    (through : f.book e.atTime = .ok rows) (sum : (f.issued rows).foldl (fun n r => n+r.amount) 0 = paid)
    (meaning : f.evidence.meaningAt now ≠ .earnest)
    (allRows : List (Payment Key Party)) (book : f.book now = .ok allRows)
    (separateTimes : ∀ r ∈ allRows, r.atTime ≠ e.atTime) :
    closeContract f e facts now = .ok (some (.outside381 .advance)) := by
  have q := f.priceAssessment e.atTime now rows paid past through sum parties purpose
  simp [Nat.ne_of_gt positive,meaning] at q
  let relevant := allRows.filter fun r => r.contract = f.contract && r.cash = f.cash
  let prices := relevant.filter fun r => f.purpose = .price && r.posting = .ordinaryPrice &&
    r.payer = f.giver && r.recipient = f.taker && r.amount > 0
  have separate (xs : List (Payment Key Party)) (sub : ∀ r ∈ xs, r ∈ allRows) :
      xs.any (fun r => decide (r.atTime = e.atTime)) = false := by
    cases b : xs.any (fun r => decide (r.atTime = e.atTime)) with
    | false => rfl
    | true =>
      obtain ⟨r,mem,eq⟩ := List.any_eq_true.mp b
      exact (separateTimes r (sub r mem) (of_decide_eq_true eq)).elim
  have a := separate (f.issued relevant) (fun r hr =>
    (List.mem_filter.mp (List.mem_filter.mp hr).1).1)
  have b := separate prices (fun r hr =>
    (List.mem_filter.mp (List.mem_filter.mp hr).1).1)
  have noneAt : ((f.issued relevant) ++ prices).any (fun r => decide (r.atTime = e.atTime)) = false := by
    let test := fun r : Payment Key Party => decide (r.atTime = e.atTime)
    have append (xs : List (Payment Key Party)) : xs.any test = false → (xs ++ prices).any test = false := by
      induction xs with
      | nil => intro _; exact b
      | cons x xs ih =>
        simp only [List.any_cons,List.cons_append]
        cases test x <;> simp <;> exact ih
    exact append _ a
  simp only [relevant,prices] at noneAt
  simp [closeContract,contract,past,finalBreach,book,q,noneAt,Option.filter,Except.mapError,
    bind,Except.bind,pure,Except.pure]

/-- Общая точка расчёта продажи для исполнения (§ 25) и состоявшегося
прекращения или окончательного неисполнения (§ 26). Выдача задатка сама
по себе не считается иным начавшимся исполнением для п. 1 ст. 381. -/
def resolveSale [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (s : SaleRecord Key Party Item)
    (incident : Option (Incident Key Party)) (facts : Facts) (now : Moment)
    (nonpayer := NonpayerRule.ordinary) : Except Issue (Outcome Key Party) := do
  let normal := fun _ : Unit =>
    (f.saleAccount s now nonpayer facts.priorRefund).map Outcome.performing |>.mapError Issue.source
  let _ ← (f.saleGiverIsBuyer s).mapError Issue.source
  let some e := incident.filter (fun e => !now.before e.atTime) | return ← normal ()
  let pre := match f.purpose with | .conclude .. => true | .price => false
  if e.contract != f.contract then
    if pre && e.contract = s.id then
      if let some signed := s.formed.filter (·.before e.atTime) then return .promiseKept s.id signed
    throw .caseMismatch
  if e.cause = .delay then return ← normal ()
  let book ← (f.book now).mapError Issue.source
  let rows := book.filter fun r => r.contract = f.contract && r.cash = f.cash
  let issues := f.issued rows
  let priceRows := book.filter fun r => r.contract = s.id && r.cash = s.cash && r.posting = .ordinaryPrice &&
    r.payer = s.sale.buyer && r.recipient = s.sale.seller && r.amount > 0
  let formed := s.formed.filter fun t => !now.before t
  let delivered := s.delivered.filter fun t => !now.before t
  if pre then
    if let some signed := formed then
      if signed.before e.atTime then return .promiseKept s.id signed
      throw .chronology
    if delivered.isSome || !priceRows.isEmpty then throw .chronology
  else
    let some signed := formed | throw .chronology
    if !signed.before e.atTime || issues.any (fun r => r.atTime.before signed) ||
        priceRows.any (fun r => r.atTime.before signed || r.atTime = e.atTime) ||
        delivered.any (fun t => t.before signed || !t.before e.atTime) then throw .chronology
  let paid := issues.foldl (fun n r => if r.atTime.before e.atTime then n+r.amount else n) 0
  let priorPrice := priceRows.filter (fun r => r.atTime.before e.atTime)
  let ordinaryPaid := priorPrice.foldl (fun n r => n+r.amount) 0
  if !pre then
    let prior ← priorReturns (rows.filter fun r => r.payer = f.taker && r.recipient = f.giver) issues e.atTime
    let gross := paid + ordinaryPaid
    if prior > 0 && facts.priorRefund.isNone && (gross > s.sale.priceRubles ||
        (delivered.isSome && gross = s.sale.priceRubles)) then throw .priorRefund
    let paidPrice := if facts.priorRefund = some .reducesEarnest then gross-prior else gross
    if paidPrice > s.sale.priceRubles then throw .division
    if delivered.isSome && paidPrice = s.sale.priceRubles then return ← normal ()
  let started := if pre then some false else if delivered.isSome || !priorPrice.isEmpty then some true
    else facts.otherPerformanceStarted
  let result ← closeContract f e {facts with otherPerformanceStarted := started} now
  match result with
  | some closed => return .closed closed
  | none => return ← normal ()

end Obligations.EarnestMoney.Settlement
