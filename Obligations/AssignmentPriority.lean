import Obligations.AssignmentSettlement

/-! Сарбаш, гл. 4, § 11, п. 4. Конкурирующие распоряжения одного цедента
одним и тем же правом. Для всех приобретателей используется одна история должника. -/
namespace Obligations.ClaimTransfer.Priority
open Surety (Moment)
variable {Key Party Item : Type}

inductive Problem where
  | bargain (why : Bargain.Problem) | future (why : Future.Problem) | ledger (why : Issue)
  | assignor | separateShares | sameDeal | sameMoment | knowledge | receipt | debtorEvidence
  deriving DecidableEq

structure Grant (Key Party : Type) where
  deal : Key
  recipient : Party
  time : Moment
  units : Nat
  deriving DecidableEq

private def earlierStamp (a b : Moment) := if a.before b then a else b

theorem earlierNoLater (a b : Moment) :
    a.before (earlierStamp a b) = false ∧ b.before (earlierStamp a b) = false := by
  unfold earlierStamp
  split <;> simp [Moment.before] at * <;> omega

structure Order (Key Party : Type) where
  first : Option (Grant Key Party)
  laterGrants : List (Grant Key Party)
  deriving DecidableEq

structure Race (Key Party Item : Type) where
  right : Future.Right Key Party Item
  history : Future.History Key Party Item
  /-- В этих договорах сравнивается непосредственное распоряжение одного владельца. -/
  offers : List (Bargain.Book Key Party Item)

private def Race.bookFor [DecidableEq Key] (race : Race Key Party Item) (offer : Bargain.Book Key Party Item) :=
  {offer with rights := race.right :: offer.rights.filter (fun other => other.claim.id != race.right.claim.id),
              history := race.history}

private def Race.schedule [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (race : Race Key Party Item)
    (book : Bargain.Book Key Party Item) (cut asOf : Moment) (includeDefective := false) : Except Problem (Option Moment) := do
  let r := race.right
  let id := r.claim.id
  if book.contract.assignor != r.claim.creditor || (book.upstream id).isSome then throw .assignor
  let (ground,price) ← (book.opening cut asOf).mapError Problem.bargain
  if ground == .notAgreed || (!includeDefective && !(ground matches .binding _)) then return none
  let some (deal,release) ← (book.dealFor id ground price cut asOf).mapError Problem.bargain | return none
  let stage ← (deal.stage r race.history.register cut asOf).mapError Problem.future
  if stage == .awaitingTransfer && release.instrument == .priceUnknown then throw (.bargain .priceEvidence)
  let .identified _ stamp := stage | return none
  return some stamp

private def Race.hasOtherLetter [DecidableEq Key] [DecidableEq Party] (race : Race Key Party Item)
    (who : Party) (stamp : Moment) : Bool :=
  race.history.notices.any fun n =>
    n.sender == race.right.claim.creditor && n.right == race.right.claim.id && n.addressedTo == race.right.claim.debtor &&
    n.namedCreditor == who && n.identifiesScope && !stamp.before n.sent &&
    (n.form == .signedPaper || n.form == .authenticatedElectronic) &&
    race.offers.any (fun b => b.contract.id == n.deal && b.contract.assignee == who) &&
    match n.delivery with
    | .received t | .deemed t => !stamp.before t
    | .unproved => true
    | .notDelivered => false

private def place (x : Moment × E) : List (Moment × E) → List (Moment × E)
  | [] => [x]
  | y :: rest => if x.1.before y.1 then x :: y :: rest else y :: place x rest

@[nospecialize, noinline] def Race.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (race : Race Key Party Item)
    (cut asOf : Moment) : Except Problem (Order Key Party) := do
  if asOf.before cut then throw (.bargain .chronology)
  if race.history.register.completeThrough.before asOf then throw (.bargain .incompleteHistory)
  let ids := race.offers.map (fun b => b.contract.id)
  if ids.eraseDups.length != ids.length then throw .sameDeal
  let mut attempts := []
  for offer in race.offers do
    let book := race.bookFor offer
    if let some stamp ← race.schedule book cut asOf then attempts := place (stamp,book) attempts
  let mut first : Option (Grant Key Party) := none
  let mut others := []
  for (stamp,book) in attempts do
    -- После первого перехода цедент больше не располагает этим правом.
    -- Позднейшие платежи проверяются в выписке действительного кредитора.
    let last := first.elim stamp (fun g => earlierStamp stamp g.time)
    let h := race.history
    let before := {book with history := {h with payments := h.payments.filter (fun e => e.time.before last)}}
    if first.isNone then
      for e in before.history.payments do
        if e.right != race.right.claim.id then continue
        let pay := match e.event with | .pay x | .payAllocated x _ => some x | _ => none
        if pay.any (fun x => x.quantity > 0 && !x.representsHolder && x.recipient != book.contract.assignee &&
            race.hasOtherLetter x.recipient e.time) then throw .debtorEvidence
    let p ← (before.rightAt race.right.claim.id stamp asOf).mapError Problem.bargain
    if !p.finding.any Finding.passes || p.assigned == 0 then continue
    if p.original != 0 then throw .separateShares
    let grant := Grant.mk book.contract.id book.contract.assignee stamp p.assigned
    if let some winner := first then
      if winner.time == stamp then throw .sameMoment
      others := {grant with units := 0} :: others
    else first := some grant
  return ⟨first,others.reverse⟩

inductive Awareness where | knew | shouldHaveKnown deriving DecidableEq
structure Knowledge (Key Party : Type) where
  right : Key
  firstDeal : Key
  actor : Party
  how : Awareness
  fromTime : Moment
  provedOn : Moment
  deriving DecidableEq

structure Risk (Key Party : Type) where
  earlier : Grant Key Party
  paidTo : Party
  amountPaid : Nat
  assignorBears : Bool
  recipientBears : Bool
  deriving DecidableEq

/-- Распределение риска после установления очередности уступок и проверки платежа. -/
def Order.paymentRisk [DecidableEq Key] [DecidableEq Party] (order : Order Key Party)
    (right : Key) (assignor : Party) (p : Payment Party Item) (paidOn : Moment)
    (facts : List (Knowledge Key Party)) (knowledgeCompleteThrough asOf : Moment) :
    Except Problem (Option (Risk Key Party)) := do
  let some first := order.first | return none
  if p.recipient == first.recipient || !order.laterGrants.any (fun g => g.recipient == p.recipient) then return none
  if knowledgeCompleteThrough.before paidOn then throw .knowledge
  let relevant := facts.filter (fun k => k.right == right && k.firstDeal == first.deal && !asOf.before k.provedOn &&
    (k.actor == assignor || k.actor == p.recipient))
  if relevant.any (fun k => k.fromTime.before first.time || k.provedOn.before k.fromTime) then throw .knowledge
  let knew := fun party => relevant.any (fun k => k.actor == party && !paidOn.before k.fromTime)
  return some ⟨first,p.recipient,p.quantity,knew assignor,knew p.recipient⟩

/-- Отрицательный результат по осведомлённости предполагает полный набор
установленных фактов. Сумма платежа сама по себе не определяет размер убытков. -/
@[nospecialize, noinline] def Race.riskAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (race : Race Key Party Item)
    (receipt : Key) (facts : List (Knowledge Key Party)) (knowledgeCompleteThrough cut asOf : Moment) :
    Except Problem (Option (Risk Key Party)) := do
  if asOf.before cut || race.history.register.completeThrough.before asOf then throw (.bargain .incompleteHistory)
  let c := race.right.claim
  let rows ← (rowsThrough c.id race.right.available cut race.history.payments true).mapError Problem.ledger
  let some row := rows.find? (fun e => e.id == receipt) | return none
  let p ← match row.event with
    | .pay p | .payAllocated p 0 => pure p
    | .payAllocated .. => throw .separateShares
    | _ => return none
  if p.payer != c.debtor || p.item != c.item then throw .receipt
  if p.quantity == 0 || p.representsHolder then return none
  let order ← race.atTime row.time asOf
  order.paymentRisk c.id c.creditor p row.time facts knowledgeCompleteThrough asOf

inductive Protection where
  /-- Установлена добросовестная опора должника на письмо цедента; доставка проверяется по журналу. -/
  | reliedOnLetter
  /-- Отдельно установленный результат спора, в том числе нулевое погашение. -/
  | established (credited : Nat)
  deriving DecidableEq

structure DebtorFinding (Key Party : Type) where
  right : Key
  receipt : Key
  firstDeal : Key
  otherDeal : Key
  recipient : Party
  basis : Protection
  knownOn : Moment

private def Race.protectedRow [DecidableEq Key] [DecidableEq Party] (race : Race Key Party Item)
    (first : Grant Key Party) (others : List (Grant Key Party)) (facts : List (DebtorFinding Key Party))
    (row : Entry Key (Posting Key Party Item)) (asOf : Moment) : Except Problem (Option (Entry Key (Posting Key Party Item))) := do
  let pay ← match row.event with
    | .pay p | .payAllocated p 0 => pure p
    | .payAllocated .. => throw .separateShares
    | .forward _ p => return if p.recipient == first.recipient then some row else none
    | _ => return some row
  if pay.representsHolder || pay.quantity == 0 || pay.recipient == first.recipient then return some row
  let rivals := others.filter (fun g => g.recipient == pay.recipient && !row.time.before g.time)
  if rivals.isEmpty then
    if race.hasOtherLetter pay.recipient row.time then throw .debtorEvidence
    return some row
  let entries := facts.filter (fun x => x.right == row.right && x.receipt == row.id && x.firstDeal == first.deal &&
    x.recipient == pay.recipient && rivals.any (fun g => g.deal == x.otherDeal) && !asOf.before x.knownOn)
  let mut amounts := []
  let c := race.right.claim
  for entry in entries do
    if entry.knownOn.before row.time then throw .debtorEvidence
    let units ← match entry.basis with
      | .established n => pure n
      | .reliedOnLetter => do
        let some other := rivals.find? (fun g => g.deal == entry.otherDeal) | throw .debtorEvidence
        let proposal : Proposal Key Party := {id := other.deal,move := ⟨c.id,c.debtor,c.creditor,other.recipient,other.time⟩,
                                              route := .agreement true true}
        let letters := race.history.notices.filter (fun n => n.sender == c.creditor)
        if (← (noticeAt letters proposal row.time).mapError Problem.ledger) != .effective then throw .debtorEvidence
        pure pay.quantity
    if units > pay.quantity then throw .debtorEvidence
    amounts := units :: amounts
  let [n] := amounts.eraseDups | throw .debtorEvidence
  return some {row with event := .protectedAtOther first.recipient pay n}

/-- Выписка победившего цессионария с отдельно установленным эффектом
платежей другому лицу. Используется и для сверки отдельных проводок. -/
@[nospecialize, noinline] def Race.adjudicated [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (race : Race Key Party Item)
    (cut asOf : Moment) (facts : List (DebtorFinding Key Party) := []) :
    Except Problem (Option (Bargain.Book Key Party Item)) := do
  let order ← race.atTime cut asOf
  let some first := order.first | return none
  let some offer := race.offers.find? (fun b => b.contract.id == first.deal) | throw .sameDeal
  let book := race.bookFor offer
  let r := race.right
  let rows ← (rowsThrough r.claim.id r.available cut race.history.payments true).mapError Problem.ledger
  let mut named := order.laterGrants
  for candidate in race.offers do
    if candidate.contract.id == first.deal || named.any (fun g => g.deal == candidate.contract.id) then continue
    let some stamp ← race.schedule (race.bookFor candidate) cut asOf true | continue
    named := ⟨candidate.contract.id,candidate.contract.assignee,stamp,0⟩ :: named
  let mut payments := []
  for row in rows do
    if let some e ← race.protectedRow first named facts row asOf then payments := e :: payments
  let actual := {book with history := {race.history with payments := payments.reverse}}
  return some actual

/-- Остаток по исходному требованию у единственного приобретателя. Юридически
зачтённый платёж другому цессионарию не отражается как фактическая выручка первого. -/
@[nospecialize, noinline] def Race.positionAt [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (race : Race Key Party Item)
    (cut asOf : Moment) (facts : List (DebtorFinding Key Party) := []) :
    Except Problem (Option (Bargain.Position Key Party Item)) := do
  let some actual ← race.adjudicated cut asOf facts | return none
  let r := race.right
  return some (← (actual.rightAt r.claim.id cut asOf).mapError Problem.bargain)

end Obligations.ClaimTransfer.Priority
