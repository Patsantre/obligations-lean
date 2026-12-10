import Obligations.CessionAdmission
import Obligations.SolidaryCreditors

/-! Смена одного участника солидарного требования. Состав кредиторов меняется
на дату уступки, общий журнал исполнения продолжается. -/
namespace Obligations.ClaimTransfer.Admission
open Surety (Moment)
open PluralObligation (Parties)
variable {Key Party Item : Type} {n face : Nat}

private def Parties.replacing [DecidableEq Party] (p : Parties Party n) (seat : Fin n) (incoming : Party) :
    Except Problem (Parties Party n) := do
  if h : ∀ i, p.member i ≠ incoming then
    if hd : incoming ≠ p.opposite then
      return {p with
        member := fun i => if i = seat then incoming else p.member i
        distinct := by
          intro i j eq
          by_cases hi : i = seat <;> by_cases hj : j = seat <;> simp [hi,hj] at eq
          · exact hi.trans hj.symm
          · exact False.elim (h j eq.symm)
          · exact False.elim (h i eq)
          · exact p.distinct i j eq
        outside := by intro i; by_cases hi : i = seat <;> simp [hi,hd,p.outside]}
    else throw .groupMembership
  else throw .groupMembership

structure Collection (Key Party : Type) (n : Nat) where
  id : Key
  actual : Party
  members : Parties Party n
  receipt : SolidaryCreditors.Receipt n

/-- Развёрстка фактически принятого этим сокредитором поступления.
Получение бывшим кредитором требует предварительно учесть его расчёт с новым. -/
def Collection.equalShares [DecidableEq Party] (r : Collection Key Party n) :
    Option (SolidaryCreditors.Distribution r.receipt) := do
  if r.actual != r.members.member r.receipt.receiver then none else
    return SolidaryCreditors.distribute r.receipt (← PluralObligation.Division.equal? n r.receipt.credited)

structure Position (Key Party : Type) (n face : Nat) where
  members : Parties Party n
  debt : SolidaryCreditors.External n face
  finding : Finding := .beforeTransfer
  collections : List (Collection Key Party n) := []
  unapplied : Nat := 0

/-- Сумма, на которую один прямой платёж погасил требование любого
сокредитора, равна зачтённой части этого платежа, в том числе при переплате. -/
theorem Position.oneReceiptForAll (s : Position Key Party n face) (receiver claimant : Fin n) (amount : Nat) :
    (s.debt.post receiver amount).claimAmount claimant + s.debt.creditable receiver amount =
      s.debt.claimAmount claimant := s.debt.conserved receiver amount

structure DemandBy (Party : Type) where
  claimant : Party
  delivered : Moment
  otherwiseEffective : Bool := true

structure CoBook (Key Party Item : Type) (n face : Nat) where
  source : Case Key Party Item
  openingMembers : Parties Party n
  seat : Fin n
  openingDebt : SolidaryCreditors.External n face
  terms : SolidaryCreditors.Terms n
  demands : List (DemandBy Party) := []

inductive CollectionIssue where
  | review (why : Problem) | direction (why : SolidaryCreditors.ReceiptIssue)
  | directPaymentRequired
  deriving DecidableEq

private def seatOf [DecidableEq Party] (p : Parties Party n) (who : Party) :=
  (Array.ofFn (fun i : Fin n => i)).toList.find? (fun i => p.member i = who)

private def CoBook.post [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : CoBook Key Party Item n face)
    (s : Position Key Party n face) (row : Entry Key (Posting Key Party Item)) : Except CollectionIssue (Position Key Party n face) := do
  let f := b.source.ledger
  let p := f.proposal
  let r ← match row.event with
    | .pay r | .payAllocated r 0 => pure r
    | _ => throw .directPaymentRequired
  if r.item != f.claim.item || r.payer != f.claim.debtor then throw (.review (.core .wrongReceipt))
  if r.quantity = 0 then return s
  let mut seat := seatOf s.members r.recipient
  if seat.isNone then
    let permitted ← if s.finding.passes && r.recipient == p.move.fromParty then do
      let states ← (noticeResults f.notices p row.time f.proofs).mapError (fun e => .review (.core e))
      (consistentNotice (states.map (fun x => x.state == .absent || x.state == .oldAgain))).mapError (fun e => .review (.core e))
    else if s.finding.protectsAssignorNotice && r.recipient == p.move.toParty then do
      let state ← (noticeAt (f.notices.filter (fun m => m.sender == p.move.fromParty)) p row.time).mapError (fun e => .review (.core e))
      if state == .uncertain then throw (.review (.core .noticeEvidence))
      pure (state == .effective)
    else pure false
    if permitted then seat := some b.seat
    else if r.representsHolder then throw .directPaymentRequired
  let some i := seat | return {s with unapplied := s.unapplied+r.quantity}
  let demands := b.demands.filterMap fun d => do
    if row.time.before d.delivered then none else
      let members := if d.delivered.before p.move.effective then b.openingMembers else s.members
      let j ← seatOf members d.claimant
      return SolidaryCreditors.Demand.mk j (.received d.delivered.day) d.otherwiseEffective
  let paid ← (SolidaryCreditors.receive s.debt s.members b.terms demands row.time.day i r.recipient
    .authorized r.quantity).mapError CollectionIssue.direction
  let receipts := if paid.receipt.credited = 0 then s.collections
    else ⟨row.id,r.recipient,s.members,paid.receipt⟩ :: s.collections
  return {s with debt := paid.account,collections := receipts,unapplied := s.unapplied+paid.excess}

/-- Выписка по прямым денежным платежам должника и уступке всей позиции одного
сокредитора. Отдельные переводы между кредиторами требуют их внутренней выписки. -/
def CoBook.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (b : CoBook Key Party Item n face)
    (cut asOf : Moment) : Except CollectionIssue (Position Key Party n face) := do
  let f := b.source.ledger
  let m := f.proposal.move
  if asOf.before cut || cut.before f.opening || !f.includesMove m.effective then throw (.review (.core .chronology))
  if f.completeThrough.before asOf then throw (.review (.core .incompleteHistory))
  if f.claim.creditor != b.openingMembers.member b.seat || f.claim.debtor != b.openingMembers.opposite ||
      !f.claim.monetary || f.scope.principal != .whole || f.claim.quantity != b.openingDebt.remaining then throw (.review .incompatibleClaim)
  let rows ← (f.paymentRows cut).mapError (fun e => .review (.core e))
  let mut s : Position Key Party n face := ⟨b.openingMembers,b.openingDebt,.beforeTransfer,[],0⟩
  for r in rows.filter (fun r => r.time.before m.effective) do s ← b.post s r
  if cut.before m.effective then return s
  let voters := (Array.ofFn b.openingMembers.member).toList
  let agreement ← match b.source.group with
    | .individual => pure none
    | .solidary named terms => do
      if !voters.all named.contains || !named.all voters.contains then throw (.review .groupMembership)
      pure terms
    | .partnership _ => throw (.review .groupMembership)
  let c := {b.source with group := .solidary voters agreement,
                          ledger := {f with payments := [],claim := {f.claim with quantity := s.debt.remaining}}}
  let current ← (c.fileThrough cut asOf).mapError CollectionIssue.review
  let transition ← current.onTransfer |>.mapError (fun e => .review (.core e))
  let members ← if transition.finding.passes then
      (Parties.replacing b.openingMembers b.seat m.toParty).mapError CollectionIssue.review
    else pure b.openingMembers
  s := {s with members,finding := transition.finding}
  for r in rows.filter (fun r => !r.time.before m.effective) do s ← b.post s r
  return s

end Obligations.ClaimTransfer.Admission
