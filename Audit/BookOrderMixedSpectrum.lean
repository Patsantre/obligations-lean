import Audit.BookOrderMixedSparse
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

structure Measure (X : Type) where
  reads : List Edge
  value : Relation → X
  stable : ∀ f g : Relation, (∀ x ∈ reads, f x = g x) → value f = value g

variable {X : Type} (cs : I → Constraint) (ids : List I) (m : Measure X)

def coordinates :=
  distinct (((support cs ids ++ m.reads).filter free).map canonical)
def spectrum :=
  let ks := coordinates cs ids m
  ((choices ks).filter fun f =>
    (ids.all fun i => (cs i).run (interpret f)) && possible ks f).map fun f => m.value (interpret f)

theorem restore (r f : Relation) (ok : chronological r)
    (same : ∀ e ∈ coordinates cs ids m, r e = f e)
    (x : Edge) (mem : x ∈ support cs ids ++ m.reads) :
    r x = interpret f x := by
  calc
    r x = interpret r x := by rw [interpret_exact ok]
    _ = _ := by
      unfold interpret
      split
      · rename_i yes
        rw [same _ ((member ..).mpr (List.mem_map_of_mem canonical (List.mem_filter.mpr ⟨mem,yes⟩)))]
      rfl

theorem spectrum_exact (y : X) :
    y ∈ spectrum cs ids m ↔
      ∃ r, chronological r ∧ (∀ i ∈ ids, (cs i).run r = true) ∧ m.value r = y := by
  have move (r f : Relation) (ok : chronological r) (same : ∀ e ∈ coordinates cs ids m, r e = f e) :
      (∀ i ∈ ids, (cs i).run r = (cs i).run (interpret f)) ∧ m.value r = m.value (interpret f) := by
    have eq := restore cs ids m r f ok same
    exact ⟨fun i h => (cs i).stable _ _ (fun x k => eq x (List.mem_append_of_mem_left _
      (includedRead cs ids i h x k))),m.stable _ _ (fun x k => eq x (List.mem_append_of_mem_right _ k))⟩
  simp only [spectrum,List.mem_map,List.mem_filter,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨f,⟨_,yes,possibleF⟩,rfl⟩
    obtain ⟨r,ok,same⟩ := (possible_exact ..).mp possibleF
    obtain ⟨h,eq⟩ := move r f ok same
    exact ⟨r,ok,fun i k => (h i k).trans (yes i k),eq⟩
  rintro ⟨r,ok,yes,rfl⟩
  obtain ⟨f,k,same⟩ := covers (coordinates cs ids m) r
  have back := fun e h => (same e h).symm
  obtain ⟨h,eq⟩ := move r f ok back
  exact ⟨f,⟨k,fun i a => (h i a).symm.trans (yes i a),(possible_exact ..).mpr ⟨r,ok,back⟩⟩,eq.symm⟩

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
