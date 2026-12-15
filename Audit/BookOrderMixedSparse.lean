import Audit.BookOrderMixedSearch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def canonical (e : Edge) := if e.1.2 < e.2.2 then e else (e.2,e.1)
def free (e : Edge) := decide (e.1.1 = e.2.1 ∧ e.1 ≠ e.2)
def interpret (r : Relation) (e : Edge) :=
  if free e then
    if e.1.2 < e.2.2 then r (canonical e) else !(r (canonical e))
  else stamped e

theorem interpret_exact {r : Relation} (ok : chronological r) : interpret r = r := by
  funext e
  unfold interpret
  split
  · rename_i h
    have ne := (of_decide_eq_true h).2
    split
    · rename_i lt
      simp [canonical,lt]
    rename_i ge
    rw [canonical,if_neg ge]
    rcases ok.1.total _ _ ne with a|b
    · rw [show r (e.2,e.1) = false from reverse ok.1 _ _ a]
      exact a.symm
    rw [show r (e.2,e.1) = true from b]
    exact (reverse ok.1 _ _ b).symm
  rename_i off
  apply Eq.symm
  apply fixed ok
  by_cases same : e.1.1 = e.2.1
  · right
    apply Classical.byContradiction
    exact fun ne => off (decide_eq_true ⟨same,ne⟩)
  exact .inl same

def sparse (c : Constraint) : Constraint where
  reads := (c.reads.filter free).map canonical
  run := fun r => c.run (interpret r)
  stable := by
    intro f g h
    apply c.stable
    intro e m
    unfold interpret
    split
    · rename_i yes
      rw [h _ (List.mem_map_of_mem canonical (List.mem_filter.mpr ⟨m,yes⟩))]
    rfl

theorem sparse_exact (c : Constraint) {r : Relation} (ok : chronological r) :
    (sparse c).run r = c.run r := by simp only [sparse,interpret_exact ok]

theorem same_search (cs : I → Constraint) (ids : List I) :
    solve (sparse ∘ cs) ids = true ↔ solve cs ids = true := by
  rw [solve_exact,solve_exact]
  constructor
  · rintro ⟨r,c,h⟩
    exact ⟨r,c,fun i m => (sparse_exact (cs i) c).symm.trans (h i m)⟩
  rintro ⟨r,c,h⟩
  exact ⟨r,c,fun i m => (sparse_exact (cs i) c).trans (h i m)⟩

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
