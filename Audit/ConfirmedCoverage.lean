import Audit.SideCoverage
namespace Obligations.Audit.ConfirmedCoverage
open Delay PortionPartitionConsistency
open Surety (Moment)
open Subsidiary (Portion)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (c : Case K P) (cut seen : Moment)

def closed :=
  (c.ends.filter fun e => e.ref == c.schedule.ref && Side.atEvent.reached cut e.when &&
      e.established.atTime seen == some true).map (·.part)

theorem member (q : Portion) :
    q ∈ closed c cut seen ↔ ∃ e ∈ c.ends, c.confirmedAt cut seen .atEvent e ∧ e.part = q := by
  simp [closed,List.mem_map,List.mem_filter,Case.confirmedAt,and_assoc]

theorem same (out) (ok : c.classifyEnds cut seen .atEvent c.ends [] []
    (fun _ m _ => .inl m) = .ok out) (p : Portion) :
    p.covered (out.val.1.map (·.part)) = p.covered (closed c cut seen) := by
  exact SideCoverage.same .atEvent c cut seen out ok p

def Plain := c.interruptions = [] ∧ c.barriers = [] ∧ c.schedule.paid = [] ∧
  Side.atEvent.reached cut c.schedule.opens = true

theorem amount (plain : Plain c cut) (p : Portion) (v : Position)
    (clock : seen.before cut = false) (completeAt : c.schedule.completeThrough.before cut = false)
    (lo : p.lo ≤ p.hi) (hi : p.hi ≤ c.schedule.units)
    (ok : c.position p cut seen = .ok v) :
    v.outstanding = p.hi - p.lo - p.covered (closed c cut seen) := by
  exact SideCoverage.amount .atEvent c cut seen plain p v clock completeAt lo hi ok

end Obligations.Audit.ConfirmedCoverage
