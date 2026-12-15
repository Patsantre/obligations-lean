import Audit.BookArchiveSchedule
import Audit.BookOrderFormCommonUnionCombine
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
open Sales.Timed.OrderAudit
open Sales.Timed.OrderAudit.FromForm.Common.Union
namespace Family
variable (ps : I → Packet P B) (vs : I → Result String P)

variable {X K : Type} [DecidableEq K] (key : X → K)

def coalesce : List X → List X
  | [] => []
  | x :: xs => if xs.any (fun y => decide (key y = key x)) then coalesce xs else x :: coalesce xs

theorem lookup (xs : List X) (x : X) (m : x ∈ xs)
    (same : ∀ y ∈ xs, key y = key x → y = x) (f : X → Bool)
    (test : ∀ y, f y = true ↔ key y = key x) :
    Events.unique ((coalesce key xs).filter f) = some x := by
  have none (ls : List X) (no : ∀ y ∈ ls, key y ≠ key x) : (coalesce key ls).filter f = [] := by
    induction ls with
    | nil => rfl
    | cons y ys ih =>
      have bad : f y ≠ true := fun h => no y (.head _) ((test y).mp h)
      have e := ih (fun z k => no z (.tail _ k))
      rw [coalesce]
      split
      · exact e
      simp [List.filter_cons,bad,e]
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    have tail := fun z (k : z ∈ ys) => same z (.tail _ k)
    rw [coalesce]
    split
    · rename_i h
      apply ih _ tail
      rcases List.mem_cons.mp m with rfl|e
      · obtain ⟨z,k,hz⟩ := List.any_eq_true.mp h
        rwa [tail z k (of_decide_eq_true hz)] at k
      exact e
    rename_i h
    rw [List.filter_cons]
    split
    · rename_i hit
      have e := same y (.head _) ((test _).mp hit)
      subst y
      rw [none ys (fun z k g => h (List.any_eq_true.mpr ⟨z,k,decide_eq_true g⟩))]
      rfl
    rename_i bad
    exact ih ((List.mem_cons.mp m).resolve_left fun e => bad ((test _).mpr (congrArg key e.symm))) tail

def payKey (x : Surety.ConsecutivePayments String P) := (debtOf x,x.suretyPayment.day)
def bank (i : I) := Events.raw (ps i).bank
def compatibleKeys := ∀ i j,
  (payKey (ps j).p = payKey (ps i).p → (ps j).p = (ps i).p) ∧
  (courtId (ps j).q = courtId (ps i).q → (ps j).q = (ps i).q) ∧
  (bankId (bank ps j) = bankId (bank ps i) → bank ps j = bank ps i) ∧
  (bankId (bank ps j) = bankId (bank ps i) → ∀ n m, (ps i).difference = some n →
    (ps j).difference = some m → m = n)

theorem required (a : Archive P) (h : ∀ i, recordedIn (ps i) (vs i) a) : compatibleKeys ps := by
  intro i j
  obtain ⟨x,y,z,_,t⟩ := h i
  obtain ⟨u,v,w,_,g⟩ := h j
  refine ⟨?_,?_,?_,?_⟩
  · intro e
    have d := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    simp only [payKey] at d b
    rw [d,b,x] at u
    exact (Option.some.inj u).symm
  · intro e
    rw [e,y] at v
    exact (Option.some.inj v).symm
  · intro e
    unfold bank at e
    rw [e,z] at w
    exact (Option.some.inj w).symm
  intro e n m r s
  unfold bank at e
  have k := g m s
  rw [e,t n r] at k
  exact (Option.some.inj k).symm
end Family
end Obligations.Audit.BookFill.ArchiveIntake
