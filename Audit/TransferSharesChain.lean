import Audit.TransferSharesEvidence

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

open LedgerGrid (State Cursor move)
abbrev LedgerOf (P : Type) := Series String P String

structure EntryResult where
  id : String
  paid : Nat
  recognized : Nat
  seller : Nat
  buyer : Nat
  deriving DecidableEq

variable (k : Case P) (seen : Moment) (g : Title P) (choose : Allocation)
variable (c : LedgerOf P)

def basis (v : Wire P) (s : State c) : Except Gap (Option Nat) :=
  let pay := cash v
  let fs := entries k seen v
  let outside := pay.recipient != c.base.claim.creditor && pay.recipient != s.account.holder
  let simple := match v.event with
    | .pay _ | .payAllocated _ _ => true
    | _ => false
  let relevant := outside && simple && !pay.representsHolder && decide (0 < pay.quantity)
  if fs.isEmpty && !(relevant && k.contest.offers.any
    (fun o => decide (o.contract.assignee = pay.recipient))) then .ok none else
  if !relevant || v.event.selfPayment || pay.payer != c.base.claim.debtor ||
      pay.item != c.base.claim.item || !s.stages.any (fun st => st.finding.passes)
    then .error (.evidence v.id) else
  match (race k.contest).atTime v.time seen with
  | .error e => .error (.order e)
  | .ok order =>
    if order.first != some g || !earlier g order.laterGrants then .error (.evidence v.id) else
    match agree g order.laterGrants v fs with
    | none => .error (.evidence v.id)
    | some n => .ok (some n)

def enact (v : Wire P) (s : State c) (n : Nat) (x : Nat) : State c × Option EntryResult :=
  let a := s.account
  let gross := (cash v).quantity
  ({s with account := applyPart a n gross x},some ⟨v.id,gross,n,x,used a n - x⟩)

def post (v : Wire P) (s : State c) : Except Gap (State c × Option EntryResult) :=
  match basis k seen g c v s with
  | .error e => .error e
  | .ok none =>
    if (choose v.id).isSome then .error (.evidence v.id) else
    match c.post s v with
    | .error e => .error (.ledger e)
    | .ok z => .ok (z,none)
  | .ok (some n) =>
    match selectFor s.account n v (choose v.id) with
    | .error e => .error e
    | .ok x => .ok (enact c v s n x)

def prepend (x : Option EntryResult) (xs : List EntryResult) :=
  match x with | none => xs | some r => r::xs

def replayRows : List (Wire P) → Cursor c → Except Gap (State c × List EntryResult)
  | [],cur =>
    match List.forIn.loop (move c) cur.fst cur.snd with
    | .error e => .error (.ledger e)
    | .ok s => .ok (s,[])
  | v::vs,cur =>
    let parts := cur.fst.span (fun x => !v.time.before x.proposal.move.effective)
    match List.forIn.loop (move c) parts.1 cur.snd with
    | .error e => .error (.ledger e)
    | .ok s =>
      match post k seen g choose c v s with
      | .error e => .error e
      | .ok (z,x) =>
        match replayRows vs ⟨parts.2,z⟩ with
        | .error e => .error e
        | .ok (a,xs) => .ok (a,prepend x xs)

def settle (stop : Moment) : Except Gap (State c × List EntryResult) :=
  match c.movesThrough stop with
  | .error e => .error (.ledger e)
  | .ok ms =>
    match c.base.paymentRows stop with
    | .error e => .error (.ledger e)
    | .ok vs => replayRows k seen g choose c vs ⟨ms,SeriesOpening.start c⟩

structure Answer (P : Type) where
  prior : Book P
  result : Result P
  disputed : List EntryResult
  deriving DecidableEq

def assess (stop : Moment) (p : Plan P) : Except Gap (Answer P) :=
  let cut := TransferMulti.cutoff k stop p
  if seen.before stop || stop.before k.row.time || !k.row.time.before p.proposal.move.effective
    then .error .dates else
  match archive k cut seen with
  | .error e => .error (.prior (.book e))
  | .ok b =>
    match (TransferMulti.wires k b).find? (fun v => !TransferMulti.check k seen v) with
    | some v => .error (.prior (.unmatched v.id))
    | none =>
      if !clean k.contest stop then .error .source else
      match raw k.contest stop with
      | .error e => .error (.ledger e)
      | .ok _ =>
        match settle k seen b.title choose (chain k cut b p) stop with
        | .error e => .error e
        | .ok (a,xs) => .ok ⟨b,TransferContinuation.report b a.account,xs⟩

end Obligations.Audit.TransferShares
