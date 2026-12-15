import Audit.BookIndemnityJoint
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable (key : String) (n : Nat)

def lock (r : Line) : Line := if r.key = key then {r with value := some n} else r

theorem lock_id (r : Line) : (lock key n r).key = r.key := by unfold lock; split <;> rfl

theorem apart (xs : Book) (h : Separate xs) : Separate (xs.map (lock key n)) := by
  induction xs with
  | nil => trivial
  | cons r xs ih =>
    rw [List.map_cons]
    refine ⟨?_,ih h.2⟩
    intro y m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rw [lock_id,lock_id]
    exact h.1 z mz

theorem lock_total (xs : Book) (p : String) (f : Allocation) :
    total p (atKey f) (xs.map (lock key n)) = total p (atKey f) xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.map_cons,total,total,ih,atKey,lock_id]
    unfold lock
    split <;> rfl

def admitted (xs : Book) := ∀ r ∈ xs, r.key = key → low r ≤ n ∧ n ≤ high r

theorem pinned (xs : Book) (t : Targets) (present : ∃ x ∈ xs, x.key = key) (f : Allocation) :
    possible xs t f ∧ f key = n ↔
      admitted key n xs ∧ possible (xs.map (lock key n)) t f := by
  constructor
  · rintro ⟨⟨fits,all⟩,eq⟩
    refine ⟨fun r m h => by rw [← eq,← h]; exact fits r m,?_,fun p => (lock_total ..).trans (all p)⟩
    intro r m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    by_cases e : x.key = key
    · simp [lock,e,low,high,eq]
    simpa only [lock,if_neg e] using fits x h
  rintro ⟨ok,hits,all⟩
  have holder (r : Line) (m : r ∈ xs) := hits _ (List.mem_map.mpr ⟨r,m,rfl⟩)
  obtain ⟨x,m,e⟩ := present
  have known := holder x m
  simp [lock,e,low,high] at known
  have eq : f key = n := by omega
  refine ⟨⟨?_,fun p => (lock_total ..).symm.trans (all p)⟩,eq⟩
  intro r h
  by_cases same : r.key = key
  · rw [same,eq]; exact ok r h same
  simpa only [lock,if_neg same] using holder r h

def feasible (xs : Book) (t : Targets) :=
  let ys := xs.map (lock key n)
  xs.all (fun r => decide (r.key = key → low r ≤ n ∧ n ≤ high r)) &&
    xs.all (fun r => decide (total r.body.pool low ys ≤ t r.body.pool ∧
      t r.body.pool ≤ total r.body.pool high ys))

end Obligations.Audit.BookIndemnity
