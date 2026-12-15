import Audit.BookOrderMixedInterHolder
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
variable (b : Ledger P) (ns : Notices P) (ls : Lines P)
    (f : Path.File P) (ref : Path.Deed P → Nat)

def mark (d : Path.Deed P) := original (assignment (Path.date d) (ref d))

theorem distinct (d : Path.Deed P) (p : Ticket P) (s : Stage P) :
    mark ref d ≠ point p ∧ mark ref d ≠ event s :=
  ⟨separateKinds _ _ _ _,separateKinds _ _ _ _⟩

def linked :=
  ∃ x, b.findDuty f.source.target = .ok x ∧ x.case.schedule.units = f.source.face

def link : Bool :=
  match b.findDuty f.source.target with
  | .error _ => false
  | .ok x => decide (x.case.schedule.units = f.source.face)

theorem link_exact : link b f = true ↔ linked b f := by
  cases h : b.findDuty f.source.target <;> simp [link,h,linked]

def full (d : Path.Deed P) (out : Setoff.Result P) : Bool :=
  match unallocated out f.source.target d with
  | .error _ => false
  | .ok n => decide (n = (Path.scope d).hi - (Path.scope d).lo)

theorem full_exact (d : Path.Deed P) (out : Setoff.Result P) :
    full f d out = true ↔ openAt out f.source.target d := by
  cases h : unallocated out f.source.target d <;> simp [full,h,openAt]

def funded (r : Relation) (d : Path.Deed P) :=
  ∃ out, balance b ns (mark ref d) ls r out ∧ openAt out f.source.target d

def inspect : List (Path.Deed P) → Constraint
  | [] => constant true
  | d :: ds => both (snapshot b ns (mark ref d) ls (fun out => constant (full f d out)))
    (inspect ds)

theorem inspect_exact {r : Relation} (hr : chronological r) (ds : List (Path.Deed P)) :
    (inspect b ns ls f ref ds).run r = true ↔ ∀ d ∈ ds, funded b ns ls f ref r d := by
  induction ds with
  | nil => simp [inspect,constant]
  | cons d ds ih =>
    simp only [inspect,both,Bool.and_eq_true,snapshot_exact _ _ _ _ hr,constant,
      full_exact,ih,List.forall_mem_cons,funded]

theorem shortfall {r : Relation} (hr : chronological r) (ds : List (Path.Deed P))
    (d : Path.Deed P) (mem : d ∈ ds) (out : Setoff.Result P)
    (valid : balance b ns (mark ref d) ls r out)
    (bad : ¬ openAt out f.source.target d) : (inspect b ns ls f ref ds).run r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v,hv,ok⟩ := (inspect_exact _ _ _ _ _ hr _).mp h d mem
  exact bad (uniqueBalance hr hv valid ▸ ok)
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
