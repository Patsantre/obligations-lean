import Audit.BookOrderMixedInterAgainstClock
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
namespace Against
def comparisons (es : List Event) := es.bind fun x => es.map fun y => (x,y)

theorem localClock (es : List Event) (a b : Relation)
    (same : ∀ e ∈ comparisons es, a e = b e) : stamp es a = stamp es b := by
  funext x
  by_cases h : x ∈ es
  · have eq (ys : List Event) (sub : ∀ y ∈ ys, y ∈ es) : rank a x ys = rank b x ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [rank,rank,ih (fun u m => sub u (.tail _ m)),same (y,x)
          ((Composition.member_bind ..).mpr ⟨y,sub y (.head _),List.mem_map_of_mem (fun z => (y,z)) h⟩)]
    simp [stamp,h,eq es (fun _ m => m)]
  simp [stamp,h]

def timed (es : List Event) (test : Clock → Bool) : Constraint :=
  sparse {reads := comparisons es,run := fun r => test (stamp es r),stable := fun a b h => congrArg test (localClock es a b h)}

theorem timed_exact {r : Relation} (hr : chronological r) (es : List Event) (test : Clock → Bool) :
    (timed es test).run r = test (stamp es r) := by
  rw [timed,sparse_exact _ hr]

theorem noCollision {r : Relation} (hr : chronological r) (es : List Event) {x y : Event}
    (hx : x ∈ es) (hy : y ∈ es) (eq : stamp es r x = stamp es r y) : x = y := by
  apply Classical.byContradiction
  intro ne
  rcases hr.1.total _ _ ne with h|h
  · have k := precedes hr es _ _ hx hy h
    simp [eq,Moment.before] at k
  have k := precedes hr es _ _ hy hx h
  simp [eq,Moment.before] at k

theorem sameDay (es : List Event) (r : Relation) (x : Event) : (stamp es r x).day = x.1.day := by
  simp [stamp,pad]; split <;> rfl

theorem opening (es : List Event) (r : Relation) (x : Event) (m : x ∈ es) :
    (pad es x.1).before (stamp es r x) = true := by
  simp [stamp,m,Moment.before,pad]; omega
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
