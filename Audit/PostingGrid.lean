import Audit.NoticeGrid

namespace Obligations.Audit.PostingGrid
open ClaimTransfer NoticeScenarios NoticeGrid
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (ts : List Moment) {xs ys : List (Notice K P)}

theorem holder (r : Related ts xs ys) (c : Series K P I) (s : Account K P c.base.claim.quantity)
    (id : K) (time : Moment) (h : time ∈ ts) (first : c.base.proposal.move.effective ∈ ts)
    (money : Payment P I) (n : Option Nat) :
    (replaceLetters c xs).base.payHolder s id time money n =
    (replaceLetters c ys).base.payHolder s id time money n := by
  simp only [replaceLetters,File.payHolder,noticeAt,
    results ts r c.base.proposal time h first,
    results ts (NoticeGrid.filter ts r c.base.claim.creditor) c.base.proposal time h first]

theorem pay (r : Related ts xs ys) (c : Series K P I) (s : Account K P c.base.claim.quantity)
    (id : K) (time : Moment) (h : time ∈ ts) (first : c.base.proposal.move.effective ∈ ts)
    (money : Payment P I) (n : Option Nat) :
    (replaceLetters c xs).base.pay s id time money n =
    (replaceLetters c ys).base.pay s id time money n := by
  have hh (a : Account K P c.base.claim.quantity) := holder ts r c a id time h first
  have nt : noticeAt (replaceLetters c xs).base.notices (replaceLetters c xs).base.proposal time
      (replaceLetters c xs).base.proofs =
      noticeAt (replaceLetters c ys).base.notices (replaceLetters c ys).base.proposal time
      (replaceLetters c ys).base.proofs := by
    simp only [noticeAt,replaceLetters,results ts r c.base.proposal time h first]
  simp only [File.pay,hh,nt]
  rfl

private def NoticeGridAccept (who : P) (a : Advice K P) :=
  a.notifiedPayee == who || a.mayAlsoPay == some who

private def action (c : Series K P I) (s : ChainState K P c.base.claim.quantity)
    (row : Entry K (Posting K P I)) (cash : Except Issue (Account K P c.base.claim.quantity))
    (guidance0 : Except Issue (List (Advice K P))) : Except Issue (ChainState K P c.base.claim.quantity) := do
  let f := c.base
  let a := s.account
  let old := f.claim.creditor
  if row.event.selfPayment then throw .wrongReceipt
  if s.stages.length ≤ 1 then
    let next ← cash
    let records := if (next.atOld.lookup row.id).isSome then (row.id,(old,f.proposal.move.toParty)) :: s.collectionParties
                   else s.collectionParties
    return {s with account := next,collectionParties := records}
  if let .protectedAtOther holder r units := row.event then return {s with account := ← f.creditProtected a holder r units}
  if let .paidForDebtor r := row.event then return {s with account := ← f.creditThird a r}
  if let .forward origin r := row.event then
    if let some lot := a.atAgents.lookup origin then
      return {s with account := ← a.forwardAgent origin lot f.claim.item r}
    let some (collector,beneficiary) := s.collectionParties.lookup origin | throw .unsupportedRemittance
    let some held := a.atOld.lookup origin | throw .unsupportedRemittance
    if collector != r.payer || r.item != f.claim.item then throw .wrongReceipt
    let already := if r.recipient = beneficiary then min r.quantity held.credited else 0
    let fresh := r.quantity-already
    if fresh > held.misdirected || (fresh>0 && r.recipient != a.holder) then throw .unsupportedRemittance
    return {s with account := a.forwardLot origin held r.recipient already fresh}
  let (r,allocation) ← match row.event with
    | .pay r => pure (r,none)
    | .payAllocated r n => pure (r,some n)
    | .forward .. | .paidForDebtor .. | .protectedAtOther .. => throw .wrongReceipt
  if r.payer != f.claim.debtor || r.item != f.claim.item then throw .wrongReceipt
  if allocation.any (· > r.quantity) then throw .paymentAllocation
  let guidance := guidance0
  let special := (r.recipient = old && a.canStillPayOld) || s.protectedFormer.contains r.recipient || r.representsHolder
  let part ← match allocation with
    | some n => pure n
    | none => do
      if r.recipient != old || a.retained = 0 then pure 0
      else if a.holderBalance = 0 then pure r.quantity
      else
        let accepts ← if old == a.holder || special then pure true else consistentNotice ((← guidance).map (fun x => NoticeGridAccept old x))
        if accepts && r.quantity ≥ a.remaining then pure a.retained
        else if !accepts && r.quantity ≤ a.retained then pure r.quantity
        else throw .paymentAllocation
  let b := if r.recipient = old then a.credit part true else {a with otherUnapplied := a.otherUnapplied+part}
  let paid := r.quantity-part
  if paid = 0 then return {s with account := b}
  if r.recipient = b.holder then return {s with account := (b.credit paid).recordReceipt r.recipient (min paid b.holderBalance)}
  if r.representsHolder && r.recipient != old &&
      !s.stages.any (fun x => x.finding.passes && x.proposal.move.fromParty == r.recipient) then
    return {s with account := b.collectForHolder row.id r.recipient paid}
  let inChain := r.recipient = old || s.stages.any (fun x => x.proposal.move.toParty = r.recipient)
  if !inChain && !special then return {s with account := {b with otherUnapplied := b.otherUnapplied+paid}}
  let protectedPayment ← if special then pure true else consistentNotice ((← guidance).map (fun x => NoticeGridAccept r.recipient x))
  let updated := if protectedPayment then (b.credit paid).storeOld row.id {credited := min paid b.holderBalance}
                 else b.storeOld row.id {misdirected := paid,possibleAssigned := min paid b.holderBalance}
  return {s with account := updated,collectionParties := (row.id,(r.recipient,b.holder)) :: s.collectionParties}

theorem post_eq (r : Related ts xs ys) (c : Series K P I) (s : ChainState K P c.base.claim.quantity)
    (row : Entry K (Posting K P I)) (time : row.time ∈ ts) (first : c.base.proposal.move.effective ∈ ts)
    (eff : ∀ a ∈ s.stages, a.proposal.move.effective ∈ ts) :
    (replaceLetters c xs).post s row = (replaceLetters c ys).post s row := by
  have move := instructions ts r c row.time time s.stages eff
  have cash : (replaceLetters c xs).base.post s.account row =
      (replaceLetters c ys).base.post s.account row := by
    simp only [File.post,pay ts r c s.account row.id row.time time first]
    rfl
  have h := congr (congrArg (action c s row) cash) move
  exact h

def Covered (s : ChainState K P n) := ∀ a ∈ s.stages, a.proposal.move.effective ∈ ts

theorem appended (c : Series K P I) (s last : ChainState K P c.base.claim.quantity)
    (p : NextTransfer K P) (prior : Covered ts s) (eff : p.proposal.move.effective ∈ ts)
    (ok : c.applyMove s p = .ok last) : Covered ts last := by
  simp only [Series.applyMove,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  repeat' first | split at ok | cases ok
  all_goals
    simp only [Covered,ChoiceLossBook.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    intro a ha
    first | subst a; exact eff | rcases ha with mem|rfl; exact prior _ mem; exact eff

end Obligations.Audit.PostingGrid
