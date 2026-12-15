import Audit.BookCashBondJoint

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (k : Bond P)

variable (j : Attempt String P) (early : Refusal)

def solveBond : Option (Proposal P × Support × Nat) := do
  let t ← solve g p a z days r ev qs ds c x e u m mode h
  let amount ← inspectBond g p a r c u t k
  return (t,amount)

def securedSolution (status : Support) (n : Nat) :=
  integrated g p a z days r ev qs ds c x e u choice m mode h y j early ∧ bondLaw g p a r c u y k status n

private theorem pairRead {α β : Type} (q : Option α) (f : α → Option β) (v : α) (w : β) :
    (do let t ← q; let a ← f t; pure (t,a) : Option (α × β)) = some (v,w) ↔
      q = some v ∧ f v = some w := by
  cases q with
  | none => simp [bind,Option.bind]
  | some t =>
    simp only [bind,Option.bind,Option.some.injEq]
    cases h : f t <;> simp [pure] <;> intro eq <;> subst t <;> simp [h]

theorem solveBond_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) (status : Support) (n : Nat) :
    solveBond g p a z days r ev qs ds c x e u m mode h k = some (y,status,n) ↔
      ∃ award, securedSolution g p a z days r ev qs ds c x e u award m mode h y k j early status n := by
  unfold solveBond
  rw [pairRead,solve_exact g p a z days r ev qs ds c x e u m mode h y j early ok iso ready]
  constructor
  · rintro ⟨⟨award,prior⟩,read⟩
    exact ⟨award,prior,(inspect_exact g p a z days r ev qs ds c x e u award m mode h y k prior.1 status n).mp read⟩
  · rintro ⟨award,prior,law⟩
    exact ⟨⟨award,prior⟩,(inspect_exact g p a z days r ev qs ds c x e u award m mode h y k prior.1 status n).mpr law⟩

theorem guarantee_bound (status : Support) (n : Nat)
    (yes : securedSolution g p a z days r ev qs ds c x e u choice m mode h y k j early status n) :
    soldBalance g p days + y.totals.discharged + y.posting.applied +
      creditedAfter (afterOffset y.totals y.posting) y.state + n ≤
      (a.debts p.tender.contract).principal ∧ n ≤ bondAvailable p u y k ∧
      (0 < n → status = .incoming) := by
  obtain ⟨prior,_,_,_,_,_,proof,le,zero⟩ := yes
  obtain ⟨_,_,_,_,_,_,_,limit⟩ := proof
  have kept := prior.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_,limit,fun pos => ?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq kept)
  · apply Classical.byContradiction
    intro no
    exact (Nat.ne_of_gt pos) (zero no)

end Obligations.Audit.BookCash
