import Audit.TransferRunCoverage
import Audit.ChainWindow

namespace Obligations.Audit.TransferContinuation
open ClaimTransfer TransferPriority TransferRun TransferReplay TransferDelta
open Surety (Moment)
variable {P : Type} [DecidableEq P]

/-- Наша реконструкция. Следующая сделка задаётся отдельно. Право, остаток,
первая сторона, даты выписки и проводки поступают из прежнего дела. -/
structure Plan (P : Type) where
  proposal : Proposal String P
  scope : Scope := {}
  terms : Terms := {}
  notices : List (Notice String P) := []
  proofs : List (TransferProof String P) := []
  subsequent : List (NextTransfer String P) := []
  immediateLinks : List (String × String) := []

def chain (k : Case P) (cut : Moment) (b : Book P) (p : Plan P) : Series String P String :=
  let t := k.contest.bundle.link.origin.target
  {base := {
    claim := ⟨t.duty,t.debtor,b.title.recipient,"RUB",b.last.due,true,.ordinary⟩
    opening := cut
    completeThrough := k.contest.through
    proposal := p.proposal
    terms := p.terms
    scope := p.scope
    payments := k.contest.original
    notices := p.notices
    proofs := p.proofs}
   subsequent := p.subsequent
   immediateLinks := p.immediateLinks}

structure Result (P : Type) where
  seller : P
  holder : P
  retained : Nat
  acquired : Nat
  performance : Nat
  identity : Nat
  deriving DecidableEq

def report (b : Book P) (a : Account String P b.last.due) : Result P :=
  ⟨b.title.recipient,a.holder,a.retained,a.holderBalance,
    (b.last.discharged - b.last.identity) + a.byPerformance,b.last.identity + a.byIdentity⟩

inductive Failure where
  | prior (reason : TransferRun.Gap)
  | dates
  | prejudged
  | disputed
  | ledger (reason : ClaimTransfer.Issue)
  | succession (reason : ClaimTransfer.Issue)
  deriving DecidableEq

def disputed (k : Case P) (cut stop seen : Moment) :=
  k.contest.original.any fun v =>
    decide (v.right = k.contest.bundle.link.origin.target.duty) &&
    cut.before v.time && !stop.before v.time &&
    (TransferArchive.material k seen).contest.evidence.any fun f =>
      decide (f.right = v.right ∧ f.receipt = v.id)

def inspect (k : Case P) (cut stop seen : Moment) (p : Plan P) : Except Failure (Result P) :=
  if seen.before stop || stop.before cut then .error .dates else
  match archive k cut seen with
  | .error e => .error (.prior e)
  | .ok b =>
    if !clean k.contest stop then .error .prejudged else
    if disputed k cut stop seen then .error .disputed else
    match raw k.contest stop with
    | .error e => .error (.ledger e)
    | .ok _ =>
      match (chain k cut b p).atTime stop with
      | .error e => .error (.succession e)
      | .ok a => .ok (report b a.account)

def realizes (k : Case P) (cut stop seen : Moment) (p : Plan P) (r : Result P) :=
  seen.before stop = false ∧ stop.before cut = false ∧
  ∃ b, archive k cut seen = .ok b ∧ (clean k.contest stop = true ∧ disputed k cut stop seen = false) ∧
  ∃ ws, raw k.contest stop = .ok ws ∧
  ∃ a, (chain k cut b p).atTime stop = .ok a ∧ report b a.account = r

theorem exact (k : Case P) (cut stop seen : Moment) (p : Plan P) (r : Result P) :
    inspect k cut stop seen p = .ok r ↔ realizes k cut stop seen p r := by
  constructor
  · intro h
    unfold inspect at h
    split at h <;> try contradiction
    rename_i time
    simp at time
    split at h <;> try contradiction
    rename_i b prev
    split at h <;> try contradiction
    rename_i good
    split at h <;> try contradiction
    rename_i clear
    split at h <;> try contradiction
    rename_i ws rows
    split at h <;> try contradiction
    rename_i a act
    exact ⟨time.1,time.2,b,prev,⟨by simpa using good,by simpa using clear⟩,ws,rows,a,act,Except.ok.inj h⟩
  rintro ⟨date,order,b,prev,⟨good,clear⟩,ws,rows,a,act,rfl⟩
  simp [inspect,date,order,prev,good,clear,rows,act]

end Obligations.Audit.TransferContinuation
