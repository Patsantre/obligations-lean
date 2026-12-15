import Audit.BookFixedJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

variable [DecidableEq K]

def setBit (k : K) (b : Bool) (f : K → Bool) := fun j => if j = k then b else f j

def choices : List K → List (K → Bool)
  | [] => [fun _ => false]
  | k :: ks =>
    let tail := choices ks
    (tail.map (setBit k false)) ++ (tail.map (setBit k true))

theorem covers (ks : List K) (f : K → Bool) :
    ∃ g ∈ choices ks, ∀ k ∈ ks, g k = f k := by
  induction ks with
  | nil => exact ⟨fun _ => false,List.Mem.head _,by simp⟩
  | cons k ks ih =>
    obtain ⟨g,m,same⟩ := ih
    refine ⟨setBit k (f k) g,?_,?_⟩
    · rw [choices]
      cases f k
      · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ m)
      exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ m)
    intro j h
    by_cases e : j = k
    · simp [setBit,e]
    exact (if_neg e).trans (same j ((List.mem_cons.mp h).resolve_left e))

structure Observation (K : Type) where
  lots : List Lot
  atTime : Moment
  key : Lot → K
  gross : Nat

variable (a : Observation K)
def keys := (a.lots.filter (fun x => decide (x.sold = a.atTime))).map a.key
def amount (f : K → Bool) := total (a.lots.filter (includeAt a.atTime (f ∘ a.key)))
def accepts (f : K → Bool) := amount a f = a.gross

theorem filter_agree {X : Type} (xs : List X) (p q : X → Bool)
    (same : ∀ i ∈ xs, p i = q i) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons,List.filter_cons,same i (.head _),ih (fun j m => same j (.tail _ m))]

theorem local_amount (f g : K → Bool) (h : ∀ k ∈ keys a, f k = g k) :
    amount a f = amount a g := by
  apply congrArg total
  apply filter_agree
  intro x m
  by_cases e : x.sold = a.atTime
  · have eq := h (a.key x) (List.mem_map_of_mem _
      (List.mem_filter.mpr ⟨m,decide_eq_true e⟩))
    simp only [includeAt,Function.comp_apply,eq]
  simp [includeAt,e]
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
