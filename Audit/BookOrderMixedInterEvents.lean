import Audit.BookOrderMixedInterUniversal
import Audit.BookOrderMixedInterLegacy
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
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (tickets : Queue P)

def cuts := seen :: tickets.map (fun p => p.payment.stamp)
def nodes (t : Moment) :=
  match noticeStages b ns t with
  | .error _ => []
  | .ok zs => (byDecision zs).map event

def points := tickets.map point ++ (cuts seen tickets).bind (nodes ns b)
def pairs (es : List Event) := es.bind fun x => es.map fun y => (x,y)

variable {r u : Relation}
def preserves (es : List Event) (r u : Relation) :=
  ∀ x ∈ es, ∀ y ∈ es, r (x,y) = u (x,y)
local notation "D" => points ns seen b tickets
local notation "C" => cuts seen tickets
local notation "A" => admitted ns seen b tickets

theorem pointIn {p : Ticket P} (m : p ∈ tickets) : point p ∈ D :=
  List.mem_append_of_mem_left _ (List.mem_map_of_mem point m)

theorem cutIn {p : Ticket P} (m : p ∈ tickets) : p.payment.stamp ∈ C :=
  .tail _ (List.mem_map_of_mem (fun z => z.payment.stamp) m)

theorem stageIn {t : Moment} (m : t ∈ C) {ys : Stages P}
    (tr : trace b ns t r ys) (s : Stage P) (h : s ∈ ys) : event s ∈ D := by
  obtain ⟨xs,read,ord,_⟩ := tr
  apply List.mem_append_of_mem_right
  refine (Composition.member_bind ..).mpr ⟨t,m,?_⟩
  rw [nodes,read]
  exact List.mem_map_of_mem _ ((order_mem ord s).mpr h)

theorem moveTrace (hu : chronological u) (ok : A u) (eq : preserves D r u)
    {t : Moment} (m : t ∈ C) {ys : Stages P} (tr : trace b ns t r ys) : trace b ns t u ys := by
  have lives : ∃ y, responds b ns t u y := by
    rcases List.mem_cons.mp m with h|k
    · subst t; exact ok.1
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp k
    exact ok.2 p h
  have same := local_order r u ys (fun x a y d =>
    eq _ (stageIn ns seen b tickets m tr x a) _ (stageIn ns seen b tickets m tr y d))
  obtain ⟨xs,read,ord,clock⟩ := tr
  obtain ⟨y,⟨_,bad,_⟩|⟨zs,⟨ws,other,o,g⟩,_⟩⟩ := lives
  · rw [read] at bad; contradiction
  rw [read] at other
  cases other
  have yes := same.symm.trans (Bool.and_eq_true _ _ |>.mp clock).1
  cases oneOrder hu ord o yes (Bool.and_eq_true _ _ |>.mp g).1
  exact ⟨xs,read,ord,g⟩

theorem filterAgree {X : Type} (xs : List X) (f g : X → Bool) (eq : ∀ x ∈ xs, f x = g x) :
    xs.filter f = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.filter_cons,eq _ (.head _),ih (fun _ m => eq _ (.tail _ m))]

theorem chain_same {root : Ledger P} {stamp : Moment} (eq : preserves D r u)
    {ps : Lines P} (paid : ∀ z ∈ ps, z.1 ∈ tickets) (ys : Stages P)
    (all : ∀ s ∈ ys, event s ∈ D) (w : Working root stamp) :
    chain r ps ys w = chain u ps ys w := by
  induction ys generalizing w with
  | nil => rfl
  | cons s ss ih =>
    have same : visible r s ps = visible u s ps :=
      filterAgree ps _ _ (fun z m => eq _ (pointIn ns seen b tickets (paid z m)) _ (all _ (.head _)))
    rw [chain,chain,same]
    exact congrArg (Except.bind _) (funext (ih (fun _ m => all _ (.tail _ m))))

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
