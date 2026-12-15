import Audit.BookReconcileSearch
namespace Obligations.Audit.BookReconcile
open BookCascade BookImpute BookQuota
open BookRefund (numbers)
open BookApportion (Amounts distinct uniqueNames)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Note where
  | payment (wire claim : String) (units : Nat)
  | balance (claim : String) (units : Nat)

structure File where
  names : List String
  steps : List Step
  initial : Amounts

variable (f : File) (ds : List Note) (t : Trace)

def supports : Note → Prop
  | .payment w i n => i ∈ f.names ∧
    ∃ r ∈ f.steps.zip t, r.1.wire.id = w ∧ r.2 i = n
  | .balance i n => i ∈ f.names ∧ finish t f.initial i = n

def confirm : Note → Bool
  | .payment w i n => decide (i ∈ f.names) &&
    (f.steps.zip t).any (fun r => decide (r.1.wire.id = w ∧ r.2 i = n))
  | .balance i n => decide (i ∈ f.names ∧ finish t f.initial i = n)

theorem confirm_exact (d : Note) : confirm f t d = true ↔ supports f t d := by
  cases d <;> simp [confirm,supports,List.any_eq_true]

def consistent := admissible f.steps f.initial t ∧ ∀ d ∈ ds, supports f t d

def solve := (search f.steps f.initial).filter fun x => ds.all (confirm f x)

theorem solve_exact (ok : wellFormed f.steps) :
    t ∈ solve f ds ↔ consistent f ds t := by
  simp only [solve,List.mem_filter,exhaustive _ _ _ ok,List.all_eq_true,confirm_exact,consistent]

theorem restrict (es : List Note) (sub : ∀ d ∈ ds, d ∈ es) (a : consistent f es t) :
    consistent f ds t := ⟨a.1,fun d m => a.2 _ (sub d m)⟩

inductive Verdict where
  | conflict | unique | ambiguous
  deriving Repr, DecidableEq

def classify : Verdict :=
  match solve f ds with
  | [] => .conflict
  | x::xs => if xs.all (fun y => decide (signature f.steps x = signature f.steps y))
      then .unique else .ambiguous

theorem conflict (ok : wellFormed f.steps) :
    classify f ds = .conflict ↔ ¬ ∃ x, consistent f ds x := by
  simp only [← solve_exact _ _ _ ok,classify]
  cases solve f ds with
  | nil => simp
  | cons x xs =>
    have m : ∃ y, y ∈ x::xs := ⟨x,.head _⟩
    dsimp only
    split <;> simp only [m,not_true] <;> simp

theorem unique (ok : wellFormed f.steps) :
    classify f ds = .unique ↔ ∃ x, consistent f ds x ∧ ∀ y, consistent f ds y → x = y := by
  simp only [← solve_exact _ _ _ ok,classify]
  cases h : solve f ds with
  | nil => simp
  | cons x xs =>
    dsimp only
    have good (y : Trace) (m : y ∈ x::xs) : admissible f.steps f.initial y :=
      ((solve_exact f ds y ok).mp (by rw [h]; exact m)).1
    constructor
    · intro a
      split at a
      · rename_i eq
        refine ⟨x,.head _,?_⟩
        intro y m
        cases m with
        | head => rfl
        | tail _ mem =>
          exact faithful _ _ _ _ (good _ (.head _)) (good _ (.tail _ mem))
            (of_decide_eq_true (List.all_eq_true.mp eq y mem))
      contradiction
    rintro ⟨z,_,e⟩
    rw [if_pos]
    apply List.all_eq_true.mpr
    intro y m
    exact decide_eq_true (congrArg (signature f.steps) ((e x (.head _)).symm.trans (e y (.tail _ m))))

end Obligations.Audit.BookReconcile
