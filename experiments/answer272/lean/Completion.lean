import Narrow
import ScopeProof

/-! Отдельное чтение узкого вопроса по всем разрешённым уточнениям.
Никакая чужая ведомость при этом не становится основанием принятия. -/
namespace Ledger.Narrow
open Audit
set_option autoImplicit false
set_option maxHeartbeats 4000000

def answerAt (g : Gate) : Option Data :=
  if admissible g then
    match byFacts g with
    | .value d => some d
    | _ => none
  else none

def across (k : Guard) : List Facts → Option Data
  | [] => none
  | v::vs =>
    let a := answerAt (k v)
    if vs.all (fun x => decide (answerAt (k x) = a)) then a else none

theorem across_iff (k : Guard) (vs : List Facts) (d : Data) :
    across k vs = some d ↔ vs ≠ [] ∧ ∀ x ∈ vs, answerAt (k x) = some d := by
  cases vs with
  | nil => simp [across]
  | cons v vs =>
    simp only [across,List.all_eq_true,decide_eq_true_eq]
    simp [List.mem_cons]
    split
    · rename_i all
      exact ⟨fun h => ⟨h,fun x hx => (all x hx).trans h⟩,fun h => h.1⟩
    · rename_i gap
      exact ⟨fun h => by contradiction, fun h => False.elim (gap (fun x hx => (h.2 x hx).trans h.1.symm))⟩

theorem from_document (k : Guard) (v : Facts) (d : Data) :
    answerAt (k v) = some d ↔
    (∃ s, accepts (k v) s = true) ∧ ∀ s, accepts (k v) s = true →
      answer (k v) s = some (.value d) := by
  rw [← (document k v).1]
  constructor
  · intro h
    unfold answerAt at h
    split at h
    · rename_i ok
      refine ⟨ok,fun s hs => ?_⟩
      rw [agrees_with_facts _ _ hs]
      cases hv : byFacts (k v) <;> simp [hv] at h ⊢
      exact h
    · contradiction
  · rintro ⟨ok,all⟩
    obtain ⟨s,hs⟩ := (document k v).1.mp ok
    have hv := all s hs
    rw [agrees_with_facts _ _ hs] at hv
    simp [answerAt,ok,Option.some.inj hv]

theorem all_refinements (k : Guard) (axes : Sheet) (d : Data) :
    across k (box axes) = some d ↔
     box axes ≠ [] ∧
     ∀ v, grid axes v = true →
       (∃ s, accepts (k v) s = true) ∧
       ∀ s, accepts (k v) s = true → answer (k v) s = some (.value d) := by
  simp only [across_iff,grid_iff,from_document]

theorem stopped_refinement (k : Guard) (axes : Sheet) (v : Facts)
    (mem : grid axes v = true) (h : admissible (k v) = false) :
    across k (box axes) = none := by
  cases e : across k (box axes) with
  | none => rfl
  | some d =>
    have val := ((across_iff ..).mp e).2 v ((grid_iff ..).mpr mem)
    simp [answerAt,h] at val

def projectOutcome (g : Gate) : Sheet :=
  [ [bit (admissible g), (byFacts g).code], (byFacts g).values ]

def recover (k : Guard) : Sheet → Sheet
  | [] => []
  | v::axes =>
    let vs := box axes
    let commonU := (across k vs).map Data.values |>.getD []
    [commonU] ++ projectOutcome (k v) ++ vs.bind (fun a => a :: projectOutcome (k a))

end Ledger.Narrow
