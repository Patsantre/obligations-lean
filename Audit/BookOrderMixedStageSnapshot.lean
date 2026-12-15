import Audit.BookOrderMixedStageJoint
import Audit.BatchTimeline
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def constant (v : Bool) : Constraint := ⟨[],fun _ => v,fun _ _ _ => rfl⟩
def both (a b : Constraint) : Constraint where
  reads := a.reads ++ b.reads
  run := fun r => a.run r && b.run r
  stable := by
    intro f g h
    simp only [a.stable f g (fun _ m => h _ (List.mem_append_of_mem_left _ m)),
      b.stable f g (fun _ m => h _ (List.mem_append_of_mem_right _ m))]

def beforePay (seen : Moment) (ref : Nat) (m : Setoff.Match) : Edge :=
  (decision m.declaration m.decision m.effective,extra seen 1 ref)

def beforeAll (out : Setoff.Result P) (seen : Moment) (ref : Option Nat) : Constraint :=
  match ref with
  | none => constant true
  | some i =>
    { reads := out.entries.map (beforePay seen i)
      run := fun r => out.entries.all (fun m => r (beforePay seen i m))
      stable := by
        intro f g h
        have eq (m) (k : m ∈ out.entries) := h _ (List.mem_map_of_mem (beforePay seen i) k)
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        exact ⟨fun a m k => (eq m k).symm.trans (a m k),fun a m k => (eq m k).trans (a m k)⟩ }

variable (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
variable (ref : Option Nat)
def snapshot : Constraint :=
  match Setoff.evaluate b ns seen with
  | .error _ => constant false
  | .ok out => both (beforeAll out seen ref)
      (check b ns seen (acceptResult out.agreesOnPostings))

def backed (r : Relation) :=
  ∃ out, Setoff.evaluate b ns seen = .ok out ∧ BatchWitness.common b ns seen seen out ∧
    (∀ i, ref = some i → ∀ m ∈ out.entries, r (beforePay seen i m) = true) ∧
    ∃ actual, Certified b ns seen r actual ∧ out.agreesOnPostings actual = true

theorem snapshot_exact (r : Relation) :
    (snapshot b ns seen ref).run r = true ↔ backed b ns seen ref r := by
  cases h : Setoff.evaluate b ns seen with
  | error err => simp [snapshot,h,constant,backed]
  | ok out =>
    have early : (beforeAll out seen ref).run r = true ↔
        ∀ i, ref = some i → ∀ m ∈ out.entries, r (beforePay seen i m) = true := by
      cases ref <;> simp [beforeAll,constant,List.all_eq_true]
    simp only [snapshot,h,both,Bool.and_eq_true,early,check_exact,backed,Except.ok.injEq]
    constructor
    · rintro ⟨a,(_|actual),yes,k⟩
      · contradiction
      exact ⟨out,rfl,BatchWitness.joint _ _ _ _ _ h,a,actual,(certified ..).mp yes,k⟩
    rintro ⟨_,rfl,_,a,actual,cert,ok⟩
    exact ⟨a,.ok actual,(certified ..).mpr cert,ok⟩

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
