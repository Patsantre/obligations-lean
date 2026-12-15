import Audit.BookAssetCutsFile
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {K P : Type} [DecidableEq K] [DecidableEq P]
abbrev Paper (K P : Type) := ClaimTransfer.File K P (Asset K)

def signature (f : Paper K P) :=
  (f.claim.id,f.claim.debtor,f.claim.creditor,f.claim.item,f.claim.quantity,
    f.claim.monetary,f.claim.character)

inductive Problem where
  | source (why : OpeningIssue)
  | stale
  | notAdjacent
  | collision
  deriving DecidableEq

def adjacent (a b : Surety.Moment) := a.day == b.day && a.withinDay+1 == b.withinDay

private def check (src : SecurityPayment.File K P) (cut : Surety.Moment) (f : Paper K P) :
    Except Problem (Paper K P) := do
  let p := f.proposal
  if !adjacent cut p.move.effective || cut.before f.opening || f.completeThrough.before p.move.effective then
    throw .notAdjacent
  if src.journal.any (fun r => r.agreement == src.terms.id && r.atTime == p.move.effective) ||
      src.terms.calendar.any (fun row => row.1 == p.move.effective) ||
      src.terms.firstOutside == some p.move.effective || src.terms.starts == p.move.effective then
    throw .collision
  let fresh ← (ClaimTransfer.File.fromSecurity src cut f.completeThrough p f.claim.character).mapError Problem.source
  if signature f != signature fresh then throw .stale
  return fresh

private theorem agrees (src : SecurityPayment.File K P) (t : Surety.Moment) (f g : Paper K P)
    (ok : check src t f = .ok g) :
    signature f = signature g ∧
    ClaimTransfer.File.fromSecurity src t f.completeThrough f.proposal f.claim.character = .ok g := by
  unfold check at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  cases h : ClaimTransfer.File.fromSecurity src t f.completeThrough f.proposal f.claim.character with
  | error e => simp [h,Except.mapError] at ok
  | ok fresh =>
    simp [h,Except.mapError] at ok
    split at ok <;> simp_all

private theorem provenance (src : SecurityPayment.File K P) (t : Surety.Moment) (f g : Paper K P)
    (ok : check src t f = .ok g) :
    ∃ s a, src.atTime t = .ok s ∧ s.debts.lookup f.proposal.move.right = some a ∧
      g.claim = Claim.ofAccount a f.claim.character ∧
      g.claim.duty g.claim.creditor g.claim.quantity SecurityPayment.Delivery.mk = a.claim := by
  have h := (agrees src t f g ok).2
  cases e : src.atTime t with
  | error err => simp [ClaimTransfer.File.fromSecurity,e,Except.mapError,bind,Except.bind] at h
  | ok s =>
    cases m : s.debts.lookup f.proposal.move.right with
    | none => simp [ClaimTransfer.File.fromSecurity,e,m,Except.mapError,bind,Except.bind] at h
    | some a =>
      simp [ClaimTransfer.File.fromSecurity,e,m,Except.mapError,bind,Except.bind,pure,Except.pure] at h
      subst g
      exact ⟨s,a,rfl,m,rfl,openingDutyAgrees a _⟩

def reopen (src : SecurityPayment.File K P) (old cut through : Surety.Moment)
    (p : Proposal K P) (ch : Character) : Except Problem (Paper K P) := do
  let f ← (ClaimTransfer.File.fromSecurity src old through p ch).mapError Problem.source
  check src cut f

theorem reconciled (src : SecurityPayment.File K P) (old cut through : Surety.Moment)
    (p : Proposal K P) (ch : Character) (g : Paper K P)
    (ok : reopen src old cut through p ch = .ok g) :
    ∃ f s a, ClaimTransfer.File.fromSecurity src old through p ch = .ok f ∧
      signature f = signature g ∧ src.atTime cut = .ok s ∧
      s.debts.lookup p.move.right = some a ∧ g.claim = Claim.ofAccount a ch ∧
      g.claim.duty g.claim.creditor g.claim.quantity SecurityPayment.Delivery.mk = a.claim := by
  cases h : ClaimTransfer.File.fromSecurity src old through p ch with
  | error err => simp [reopen,h,Except.mapError,bind,Except.bind] at ok
  | ok f =>
    simp [reopen,h,Except.mapError,bind,Except.bind] at ok
    obtain ⟨s,a,b,c,d,e⟩ := provenance src cut f g ok
    refine ⟨f,s,a,rfl,(agrees src cut f g ok).1,b,?_,?_,e⟩ <;>
      unfold ClaimTransfer.File.fromSecurity at h <;>
      simp only [bind,Except.bind,pure,Except.pure] at h <;>
      split at h <;> try contradiction
    all_goals split at h <;> cases h <;> assumption

theorem adjacentGap (t u : Surety.Moment) (h : adjacent t u = true)
    (v : Surety.Moment) (a : t.before v = true) : v.before u = false := by
  simp [adjacent,Surety.Moment.before] at *
  omega

end Obligations.Audit.BookAssetCuts
