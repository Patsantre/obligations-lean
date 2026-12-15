import Audit.BookCashRepeat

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
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

variable (f : Closing) (first second : Proposal P) (before after : Nat)

theorem common_choice (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    (read : solveBond g p a z days r ev qs ds c x e u m mode h k = some (y,status,n)) :
    securedSolution g p a z days r ev qs ds c x e u (pick g days) m mode h y k j early status n := by
  obtain ⟨award,⟨w,tail⟩,bond⟩ := (solveBond_exact g p a z days r ev qs ds c x e u m mode h y k j early ok iso ready status n).mp read
  exact ⟨⟨(representative_solution g p a z days r ev qs ds c x e u m mode h y ok).mp ⟨award,w⟩,tail⟩,bond⟩

def closedBond :=
  securedSolution g p a z days r ev qs ds c x e u (pick g days) m mode h first k j early .incoming before ∧
  securedSolution g p a z days r ev qs ds c x e (middlePlan p c u f) (pick g days) m mode h second k j early .incoming after ∧
  securedSolution g p a z days r ev qs ds c x e (finalPlan p c u k f) (pick g days) m mode h y k j early status n ∧
  repeatLaw p c u y k f first before after ∧
  historyClosed g p a r c (finalPlan p c u k f) h y k last ∧
  ∀ amount, ∃ d, (dualBalance p (finalPlan p c u k f) y k last).distribute amount = .ok d ∧
    allocationLaw g p a days (finalPlan p c u k f) h y k last amount d

theorem closing_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    (facts : closingFacts p c u y k f first second before after) :
    closedBond g p a z days r ev qs ds c x e u m mode h y k j early status n last f first second before after ↔
      threeReads g p a z days r ev qs ds c x e u m mode h y k status n f first second before after ∧
      historyClosed g p a r c (finalPlan p c u k f) h y k last := by
  constructor
  · rintro ⟨one,two,three,_,closed,_⟩
    exact ⟨⟨(solveBond_exact g p a z days r ev qs ds c x e u m mode h first k j early ok iso ready .incoming before).mpr ⟨_,one⟩,
      (solveBond_exact g p a z days r ev qs ds c x e (middlePlan p c u f) m mode h second k j early ok iso ready .incoming after).mpr ⟨_,two⟩,
      (solveBond_exact g p a z days r ev qs ds c x e (finalPlan p c u k f) m mode h y k j early ok iso ready status n).mpr ⟨_,three⟩⟩,closed⟩
  · rintro ⟨⟨one,two,three⟩,closed⟩
    have result := common_choice g p a z days r ev qs ds c x e (finalPlan p c u k f) m mode h y k j early status n ok iso ready three
    exact ⟨common_choice g p a z days r ev qs ds c x e u m mode h first k j early .incoming before ok iso ready one,
      common_choice g p a z days r ev qs ds c x e (middlePlan p c u f) m mode h second k j early .incoming after ok iso ready two,
      result,repeat_read p c u y k f first second before after facts,closed,
      distribute_all g p a z days r ev qs ds c x e (finalPlan p c u k f) (pick g days) m mode h y k j early status n last result closed⟩

end Obligations.Audit.BookCash
