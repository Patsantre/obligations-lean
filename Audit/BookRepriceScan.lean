import Audit.BookRepriceDetailed
import Audit.BookRepriceCheck
namespace Obligations.Audit.BookReprice
open BookFill.ChargeTests BookChronology
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def qualify (a : Notice) := if a.day = 1 then {a with value := 0} else a

def stated (n : Nat) (a : Notice) := min a.value (min (n - paid a) ((if a.day = 1 then 0 else 0 + min n 2100) - paid a))

def add (n : Nat) (a : Notice) (s : State) : State :=
  ⟨s.1,max s.2.1 (stated n a - (1400-paid a)),s.2.2 + stated n a⟩

theorem one (n : Nat) (a : Notice) (s : State) :
    step (atFace n).file endDate 8 (note a) s = .ok (.yield (add n a s)) := by
  obtain ⟨d,v,h⟩ := a
  rcases days ⟨d,v,h⟩ with a|a|a|a|a|a <;> change d = _ at a <;> subst d <;> rfl

def run (n : Nat) (xs : List Notice) (s : State) := xs.foldl (fun b a => add n a b) s

theorem execute (n : Nat) (xs : List Notice) (s : State) :
    scan (atFace n).file endDate 8 (journal xs) s = .ok (run n xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change scan _ _ _ (note a :: journal xs) s = _
    unfold scan
    rw [List.forIn_cons,one]
    exact ih _

theorem stepBound (a : Notice) : paid a ≤ 1400 := by
  unfold paid
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem takeCap (k a b : Nat) : min k (max a b) = max (min k a) (min k b) := by omega

theorem eachBound (n : Nat) (a : Notice) :
    min (min 500 (n-1400)) (stated n a - (1400-paid a)) =
    min (min 500 (n-1400)) (reach (qualify a)) := by
  have p := stepBound a
  unfold stated qualify
  split
  · next h => simp [reach,paid,h]
  unfold reach
  rw [Nat.zero_add]
  have h : min (n-paid a) (min n 2100 - paid a) = min n 2100 - paid a := by omega
  rw [h]
  omega

theorem peakBound (n : Nat) (xs : List Notice) (s : State) :
    min (min 500 (n-1400)) (run n xs s).2.1 =
      min (min 500 (n-1400)) (max s.2.1 (peak (xs.map qualify))) := by
  induction xs generalizing s with
  | nil => simp [run,peak]
  | cons a xs ih =>
    change min _ (run n xs (add n a s)).2.1 = _
    rw [ih,List.map_cons,peak]
    simp only [add,takeCap,eachBound,Nat.max_assoc]

theorem read (e : Edit) (xs : List Notice) :
    BookAfterCut.lo (signature (some e) (journal xs)) = answer e (xs.map qualify) := by
  change min (limit e) (summaryOf (atFace (protectedFace e)) endDate 8 (journal xs)).2.1 = _
  rw [summaryOf,execute]
  simpa only [Except.toOption,Option.getD,answer,limit,Nat.zero_max] using
    peakBound (protectedFace e) xs ⟨0,0,0⟩

end Obligations.Audit.BookReprice
