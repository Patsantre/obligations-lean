import Audit.BookPaperCutsFile
namespace Obligations.Audit.BookPaperCuts
open ClaimTransfer ClaimTransfer.Defences
open BookAssetCuts BookCessionPapers
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def ratio (n d : Nat) : Scope := {principal := .fraction n d}

theorem one (n d : Nat) : (ratio n d).divide 1 true false = .ok ⟨1,false⟩ ↔
    0 < d ∧ n = d := by
  have e := (BookPortion.resolved (.fraction n d) ⟨1,1⟩).trans (BookPortion.fraction ..)
  change (ratio n d).divide 1 true false = .ok ⟨1,false⟩ ↔
    0 < d ∧ n ≤ d ∧ 1*n = 1*d at e
  rw [e]
  simp
  omega

def splitChain (b : Bool) : Chain :=
  let c := chain b
  let f := c.base
  {c with base := {f with scope := ratio 1 2}}

def alt : Dossier :=
  (reopen (BookEarnestCuts.posted true 55 6) ⟨47,1⟩ stamp last buy .ordinary).toOption.get (by decide)

def half (b : Bool) : Chain :=
  let c := chain b
  {c with base := {alt with scope := ratio 1 2,notices := c.base.notices}}

def amounts (c : Chain) :=
  (c.atTime last).map fun s =>
    (s.account.retained,s.account.holderBalance,s.stages.map Stage.quantity)

theorem divided (b : Bool) :
    amounts (chain b) = .ok (0,1,[1,1]) ∧
    amounts (splitChain b) = .error .fractionalUnit ∧
    amounts (half b) = .ok (13,13,[13,13]) ∧
    (half b).mainHistory last = .error .partialTitle ∧
    (half b).claimsAt last SecurityPayment.Delivery.mk =
      .ok (some ⟨1,2,.perform ⟨.money 7,13⟩⟩,some ⟨1,5,.perform ⟨.money 7,13⟩⟩) ∧
    assess (half b) (ground 2) 2 last = .ok .noTitle ∧
    assess (half b) (ground 2) 5 last = .ok .preserved := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive Side where | retained | assigned deriving DecidableEq

def observed (c : Chain) (side : Side) (holder : Nat) (g : Ground Nat Nat) :
    Except Defences.Problem Outcome := do
  if side = .assigned then return ← assess c g holder last
  let a ← (c.atTime last).mapError Defences.Problem.transfer
  let f := c.base.claim
  if g.right != f.id || g.debtor != f.debtor || g.former != f.creditor || g.fromSeat != .original then
    return .wrongClaim
  if holder != f.creditor || a.account.retained = 0 then return .noTitle
  if !g.established || last.before g.arisen then return .notEstablished
  if g.learned.any (·.before g.arisen) then throw .chronology
  return .own

theorem retained (b : Bool) :
    observed (half b) .retained 2 (ground 5) = .ok .own ∧
    observed (half b) .assigned 5 (ground 5) = .ok .laterGround ∧
    observed (chain b) .retained 2 (ground 5) = .ok .noTitle ∧
    observed (half b) .retained 5 (ground 5) = .ok .noTitle := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem ownRequiresBalance (c : Chain) (holder : Nat) (g : Ground Nat Nat)
    (h : observed c .retained holder g = .ok .own) :
    ∃ a, c.atTime last = .ok a ∧ 0 < a.account.retained ∧ holder = c.base.claim.creditor := by
  cases e : c.atTime last with
  | error err => simp [observed,e,Except.mapError,bind,Except.bind,pure,Except.pure] at h
  | ok a =>
    refine ⟨a,rfl,?_⟩
    simp [observed,e,Except.mapError,bind,Except.bind,pure,Except.pure] at h
    repeat' first | contradiction | split at h
    all_goals simp_all
    omega

end Obligations.Audit.BookPaperCuts
