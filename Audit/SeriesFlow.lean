import Audit.FileFlow
import Obligations.SuccessiveNotice

namespace Obligations.Audit.SeriesFlow
open ClaimTransfer AccountFlow FileFlow
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable (c : Series K P I) (s b : ChainState K P c.base.claim.quantity)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private def finish (row : Entry K (Posting K P I)) (r : Payment P I) (part : Nat) (special : Bool)
    (guidance : Except Issue (List (Advice K P))) : Except Issue (ChainState K P c.base.claim.quantity) := do
  let a := s.account
  let old := c.base.claim.creditor
  let b := if r.recipient = old then a.credit part true else {a with otherUnapplied := a.otherUnapplied+part}
  let paid := r.quantity-part
  if paid = 0 then return {s with account := b}
  if r.recipient = b.holder then return {s with account := (b.credit paid).recordReceipt r.recipient (min paid b.holderBalance)}
  if r.representsHolder && r.recipient != old &&
      !s.stages.any (fun x => x.finding.passes && x.proposal.move.fromParty == r.recipient) then
    return {s with account := b.collectForHolder row.id r.recipient paid}
  let inChain := r.recipient = old || s.stages.any (fun x => x.proposal.move.toParty = r.recipient)
  if !inChain && !special then return {s with account := {b with otherUnapplied := b.otherUnapplied+paid}}
  let protectedPayment ← if special then pure true else consistentNotice ((← guidance).map (fun x => x.notifiedPayee == r.recipient || x.mayAlsoPay == some r.recipient))
  let updated := if protectedPayment then (b.credit paid).storeOld row.id {credited := min paid b.holderBalance}
                 else b.storeOld row.id {misdirected := paid,possibleAssigned := min paid b.holderBalance}
  return {s with account := updated,collectionParties := (row.id,(r.recipient,b.holder)) :: s.collectionParties}

private def direct (row : Entry K (Posting K P I)) (r : Payment P I) (allocation : Option Nat) : Except Issue (ChainState K P c.base.claim.quantity) := do
  let f := c.base
  let a := s.account
  let old := f.claim.creditor
  if r.payer != f.claim.debtor || r.item != f.claim.item then throw .wrongReceipt
  if allocation.any (· > r.quantity) then throw .paymentAllocation
  let guidance := c.possibleInstructions s.stages row.time
  let special := (r.recipient = old && a.canStillPayOld) || s.protectedFormer.contains r.recipient || r.representsHolder
  let part ← match allocation with
    | some n => pure n
    | none => do
      if r.recipient != old || a.retained = 0 then pure 0
      else if a.holderBalance = 0 then pure r.quantity
      else
        let accepts ← if old == a.holder || special then pure true else consistentNotice ((← guidance).map (fun x => x.notifiedPayee == old || x.mayAlsoPay == some old))
        if accepts && r.quantity ≥ a.remaining then pure a.retained
        else if !accepts && r.quantity ≤ a.retained then pure r.quantity
        else throw .paymentAllocation
  finish c s row r part special guidance

private def action (row : Entry K (Posting K P I)) : Except Issue (ChainState K P c.base.claim.quantity) := do
  let f := c.base
  let a := s.account
  let old := f.claim.creditor
  if row.event.selfPayment then throw .wrongReceipt
  if s.stages.length ≤ 1 then
    let next ← f.post a row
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
  direct c s row r allocation

theorem factor (row : Entry K (Posting K P I)) : c.post s row = action c s row := by rfl

variable (row : Entry K (Posting K P I))

private theorem branch {α : Type} {p : Prop} [Decidable p] {x y z : α} (e : (if p then x else y) = z) :
    x = z ∨ y = z := by split at e <;> simp [e]

private theorem finalStep (r : Payment P I) (part : Nat) (special : Bool) (guidance)
    (ok : finish c s row r part special guidance = .ok b) :
    b.stages = s.stages ∧ Paid s.account b.account := by
  let mid := if r.recipient = c.base.claim.creditor then s.account.credit part true
           else {s.account with otherUnapplied := s.account.otherUnapplied+part}
  have before : Paid s.account mid := by
    dsimp only [mid]
    split
    · exact credit _ _ _
    exact same _
  simp only [finish,pure,Except.pure,ok_bind] at ok
  rcases branch ok with eq | ok
  · cases eq; exact ⟨rfl,before⟩
  rcases branch ok with eq | ok
  · cases eq
    exact ⟨rfl,AccountFlow.trans before (AccountFlow.trans (credit mid _ false) (record _ _ _))⟩
  rcases branch ok with eq | ok
  · cases eq; exact ⟨rfl,AccountFlow.trans before (collect mid _ _ _)⟩
  rcases branch ok with eq | ok
  · cases eq; exact ⟨rfl,before⟩
  rcases branch ok with eq | ok
  · cases eq; exact ⟨rfl,AccountFlow.trans before (credit mid (r.quantity-part) false)⟩
  obtain ⟨_,_,u⟩ := (bind_ok ..).mp ok
  obtain ⟨flag,_,e⟩ := (bind_ok ..).mp u
  cases flag <;> cases e
  · exact ⟨rfl,before⟩
  exact ⟨rfl,AccountFlow.trans before (credit mid (r.quantity-part) false)⟩

private theorem directStep (r : Payment P I) (k : Option Nat)
    (ok : direct c s row r k = .ok b) :
    b.stages = s.stages ∧ Paid s.account b.account := by
  simp only [direct,pure,Except.pure,ok_bind,err_bind] at ok
  repeat' first | exact finalStep c s b row _ _ _ _ ok | contradiction | split at ok
  all_goals
    obtain ⟨_,_,u⟩ := (bind_ok ..).mp ok
    repeat' first | exact finalStep c s b row _ _ _ _ u | contradiction | split at u
    all_goals
      obtain ⟨_,_,v⟩ := (bind_ok ..).mp u
      repeat' first | exact finalStep c s b row _ _ _ _ v | contradiction | split at v

theorem post (ok : c.post s row = .ok b) :
    b.stages = s.stages ∧ Paid s.account b.account := by
  rw [factor] at ok
  simp only [action,pure,Except.pure,ok_bind,err_bind] at ok
  split at ok
  · contradiction
  split at ok
  · obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
    cases e
    exact ⟨rfl,FileFlow.post _ _ _ _ h⟩
  split at ok
  · obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
    cases e
    exact ⟨rfl,protectedPayment _ _ _ _ _ _ h⟩
  split at ok
  · obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
    cases e
    exact ⟨rfl,third _ _ _ _ h⟩
  split at ok
  · split at ok
    · obtain ⟨_,h,e⟩ := (bind_ok ..).mp ok
      cases e
      exact ⟨rfl,agent _ _ _ _ _ _ h⟩
    split at ok
    · split at ok
      · split at ok
        · contradiction
        repeat' first | split at ok | contradiction | cases ok
        all_goals exact ⟨rfl,forward s.account _ _ _ _ _⟩
      contradiction
    contradiction
  split at ok <;> first | contradiction | exact directStep c s b row _ _ ok

end Obligations.Audit.SeriesFlow
