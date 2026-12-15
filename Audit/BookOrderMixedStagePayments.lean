import Audit.BookOrderMixedStageSnapshot
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

open BatchTimeline (Ledger Notices write updateBook applyOne)
open BatchPayments (Answer)
abbrev Payments (P : Type) := List (BatchTimeline.Event P)
variable (ns : Notices P) (seen : Moment) (ref : Moment → Nat)

def punctual : Payments P → Bool
  | [] => true
  | [e] => !seen.before e.stamp
  | e :: f :: tail => e.stamp.before f.stamp && punctual (f :: tail)

theorem punctual_exact (es : Payments P) :
    punctual seen es = true ↔ BatchTimeline.ordered seen es := by
  induction es with
  | nil => simp [punctual,BatchTimeline.ordered]
  | cons e es ih =>
    cases es with
    | nil => simp [punctual,BatchTimeline.ordered]
    | cons f es => rw [punctual,BatchTimeline.ordered,Bool.and_eq_true,ih]

def prepare : Ledger P → Payments P → Constraint
  | b,[] => snapshot b ns seen none
  | b,e :: es =>
    match applyOne ns b e with
    | none => constant false
    | some x =>
      let id := some (ref e.stamp)
      both (snapshot b ns e.stamp id) (both (snapshot (write b e x) ns e.stamp id)
        (prepare (write b e x) es))

def history (r : Relation) : Ledger P → Payments P → List Answer → Prop
  | b,[],[] => backed b ns seen none r
  | b,e :: es,x :: xs =>
    BatchTimeline.accepted ns b e x ∧
    backed b ns e.stamp (some (ref e.stamp)) r ∧
    backed (write b e x) ns e.stamp (some (ref e.stamp)) r ∧
    history r (write b e x) es xs
  | _,_,_ => False

theorem prepare_exact (r : Relation) (b : Ledger P) (es : Payments P) :
    (prepare ns seen ref b es).run r = true ↔ ∃ xs, history ns seen ref r b es xs := by
  induction es generalizing b with
  | nil =>
    rw [prepare,snapshot_exact]
    exact ⟨fun h => ⟨[],h⟩,by rintro (⟨(_|_),h⟩); exact h; contradiction⟩
  | cons e es ih =>
    constructor
    · intro ok
      cases h : applyOne ns b e with
      | none => simp [prepare,h,constant] at ok
      | some x =>
        simp only [prepare,h,both,Bool.and_eq_true,snapshot_exact,ih] at ok
        obtain ⟨a,c,xs,tail⟩ := ok
        exact ⟨x :: xs,(BatchTimeline.apply_iff ..).mp h,a,c,tail⟩
    rintro ⟨(_|⟨x,xs⟩),h⟩
    · contradiction
    rw [history] at h
    obtain ⟨valid,a,c,tail⟩ := h
    simp only [prepare,(BatchTimeline.apply_iff ..).mpr valid,both,Bool.and_eq_true,snapshot_exact,ih]
    exact ⟨a,c,xs,tail⟩


theorem reconstruct (r : Relation) (b : Ledger P) (es : Payments P) (xs : List Answer)
    (h : history ns seen ref r b es xs) :
    BatchTimeline.replay ns b es = some xs ∧ backed (updateBook b es xs) ns seen none r := by
  induction es generalizing b xs with
  | nil =>
    cases xs with
    | nil => exact ⟨rfl,h⟩
    | cons => contradiction
  | cons e es ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [history] at h
      obtain ⟨pass,final⟩ := ih _ _ h.2.2.2
      exact ⟨(BatchTimeline.replay_iff ..).mpr ⟨h.1,(BatchTimeline.replay_iff ..).mp pass⟩,final⟩

variable (b : Ledger P) (es : Payments P)
def checkPayments := sparse (both (constant (punctual seen es)) (prepare ns seen ref b es))
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
def includePayments : Option J → Constraint
  | none => checkPayments ns seen ref b es
  | some j => rules j

theorem payments105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    audit a.journal rows vs edge (includePayments ns seen ref b es rules) ids (none :: js.map some) = some true ↔
      BatchTimeline.ordered seen es ∧ ∃ r, fits ds policy vs edge rules r ∧
        ∃ xs, history ns seen ref r b es xs ∧ BatchTimeline.replay ns b es = some xs ∧
          backed (updateBook b es xs) ns seen none r := by
  have full : ∀ j : Option J, j ∈ none :: js.map some := by
    rintro (_|j)
    · exact .head _
    exact .tail _ (List.mem_map_of_mem some (cj j))
  rw [finite105 _ _ _ _ _ h _ _ ci full]
  constructor
  · rintro ⟨r,ok,c,all,w⟩
    have result : (both (constant (punctual seen es)) (prepare ns seen ref b es)).run r = true :=
      (sparse_exact _ c).symm.trans (all none)
    simp only [both,constant,Bool.and_eq_true,punctual_exact,prepare_exact] at result
    obtain ⟨clock,xs,valid⟩ := result
    exact ⟨clock,r,⟨ok,c,fun j => all (some j),w⟩,xs,valid,reconstruct _ _ _ _ _ _ _ valid⟩
  rintro ⟨clock,r,⟨ok,c,all,w⟩,xs,valid,_⟩
  refine ⟨r,ok,c,?_,w⟩
  rintro (_|j)
  · apply (sparse_exact _ c).trans
    simp only [both,constant,Bool.and_eq_true,punctual_exact,prepare_exact]
    exact ⟨clock,xs,valid⟩
  exact all j

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
