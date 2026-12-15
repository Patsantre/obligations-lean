import Audit.BookOrderMixedStagePayments
import Audit.BookOrderMixedStageLimit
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

variable {A : Type}
theorem mappedAny (xs : List A) (f : A → Constraint) (test : Constraint → Bool) :
    (xs.map f).any test = xs.any (fun x => test (f x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [List.any,ih]

def compiled (cs : List Constraint) : Constraint where
  reads := cs.bind Constraint.reads
  run := fun r => cs.any fun c => c.run r
  stable := by
    intro g h eq
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro x
    apply and_congr_right
    intro m
    rw [x.stable g h (fun e k => eq e ((Composition.member_bind ..).mpr ⟨x,m,k⟩))]

def anyOf (xs : List A) (f : A → Constraint) := compiled (xs.map f)

theorem any_exact (xs : List A) (f : A → Constraint) (r : Relation) :
    (anyOf xs f).run r = true ↔ ∃ x ∈ xs, (f x).run r = true := by
  simp [anyOf,compiled,mappedAny,List.any_eq_true]

def select (allow : A → A → Bool) : List A → List (A × List A)
  | [] => []
  | y :: ys => (y,ys) :: (((select allow ys).filter fun z => allow z.1 y).map
      fun z => (z.1,y :: z.2))

theorem size (allow : A → A → Bool) (xs : List A) (x : A) (rest : List A)
    (m : (x,rest) ∈ select allow xs) : xs.length = rest.length + 1 := by
  induction xs generalizing rest with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with eq|tail
    · cases eq; rfl
    obtain ⟨⟨z,zs⟩,k,eq⟩ := List.mem_map.mp tail
    cases eq
    simp [ih _ (List.mem_filter.mp k).1]

def skipStage (x y : Stage P) := decide (x.decision = y.decision ∧ x.notice.id ≠ y.notice.id)

theorem pick_exact (xs : Stages P) (x : Stage P) (rest : Stages P) :
    (x,rest) ∈ select skipStage xs ↔ Pick xs x rest := by
  induction xs generalizing x rest with
  | nil => constructor <;> intro h <;> cases h
  | cons y ys ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with eq|tail
      · cases eq; exact .head _ _
      obtain ⟨⟨z,zs⟩,k,eq⟩ := List.mem_map.mp tail
      cases eq
      obtain ⟨choice,pass⟩ := List.mem_filter.mp k
      exact .later ((ih _ _).mp choice) (of_decide_eq_true pass).1 (of_decide_eq_true pass).2
    intro h
    cases h with
    | head => exact .head _
    | later pick time distinct =>
      exact .tail _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr
        ⟨(ih _ _).mpr pick,decide_eq_true ⟨time,distinct⟩⟩,rfl⟩)

def arrange : Nat → Stages P → (Stages P → Constraint) → Constraint
  | 0,_,k => k []
  | n+1,xs,k => anyOf (select skipStage xs) fun z =>
      arrange n z.2 (fun ys => k (z.1 :: ys))

theorem arrange_exact (r : Relation) (n : Nat) (xs : Stages P) (k : Stages P → Constraint)
    (len : xs.length = n) :
    (arrange n xs k).run r = true ↔ ∃ ys, StageOrder xs ys ∧ (k ys).run r = true := by
  induction n generalizing xs k with
  | zero =>
    cases xs with
    | cons => contradiction
    | nil =>
      refine ⟨fun h => ⟨[],.nil,h⟩,?_⟩
      rintro ⟨ys,ord,h⟩
      cases ord with
      | nil => exact h
      | next p _ => cases p
  | succ n ih =>
    rw [arrange,any_exact]
    constructor
    · rintro ⟨⟨x,zs⟩,m,h⟩
      have l := size _ _ _ _ m
      obtain ⟨ys,ord,pass⟩ := (ih zs (fun ys => k (x :: ys)) (by omega)).mp h
      exact ⟨_,.next ((pick_exact ..).mp m) ord,pass⟩
    rintro ⟨ys,ord,h⟩
    cases ord with
    | nil => contradiction
    | @next _ x zs tail pick rest =>
      have m := (pick_exact ..).mpr pick
      have l := size _ _ _ _ m
      exact ⟨(x,zs),m,(ih zs (fun ys => k (x :: ys)) (by omega)).mpr ⟨tail,rest,h⟩⟩

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
