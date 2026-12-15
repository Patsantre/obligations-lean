import Audit.BookSourceOrdersOptions
namespace Obligations.Audit.BookSourceOrders
open BookPriority
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open BookRanks ProperPerformanceConsistency Consistency Composition

variable {Y : Type}
abbrev Requests (Y : Type) := List (Y × Question)
abbrev Resolved (Y : Type) := List (Y × Question × Result)

def branches : Requests Y → List (Resolved Y)
  | [] => [[]]
  | (y,q)::xs => (casesOf q).bind fun z => (branches xs).map fun ys => (y,q,z)::ys

inductive faithful : Requests Y → Resolved Y → Prop where
  | nil : faithful [] []
  | cons {y : Y} {q : Question} {z : Result} {xs : Requests Y} {ys : Resolved Y}
      (b : ∃ f, completes q.data f ∧ z = search f (route q.origin))
      (t : faithful xs ys) : faithful ((y,q)::xs) ((y,q,z)::ys)

def present (ys : Resolved Y) := ys.all fun u => !(values u.2.1 u.2.2).isEmpty

def amounts (ys : Resolved Y) :=
  ys.bind fun u => (values u.2.1 u.2.2).map fun n => (u.1,n)

def consistentAmount (q : Question) :=
  (demands q).all fun x => (demands q).all fun y => x == y

def respects (ys : Resolved Y) (read : Y → Option Nat) :=
  ∀ u ∈ ys, ∃ n, read u.1 = some n ∧ Witness performance (hearing u.2.1 u.2.2 n) .proper

theorem branchSpec (xs : Requests Y) (ys : Resolved Y) : ys ∈ branches xs ↔ faithful xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; simp [branches] at h; subst ys; exact .nil
    intro h; cases h; simp [branches]
  | cons a xs ih =>
    rcases a with ⟨y,q⟩
    rw [branches,bindMem]
    constructor
    · rintro ⟨z,h,m⟩
      obtain ⟨us,g,rfl⟩ := List.mem_map.mp m
      obtain ⟨f,c,rfl⟩ := (exactList _ _ (routes q.origin) _).mp h
      exact .cons ⟨f,c,rfl⟩ ((ih _).mp g)
    intro h
    cases h with
    | cons b t =>
      obtain ⟨f,c,rfl⟩ := b
      exact ⟨_,covers _ _ _ c,List.mem_map.mpr ⟨_,(ih _).mpr t,rfl⟩⟩

theorem resolved (ys : Resolved Y) (read : Y → Option Nat) :
    respects ys read ↔ present ys = true ∧ ∀ y n, (y,n) ∈ amounts ys → read y = some n := by
  have cov : present ys = true ↔ ∀ u ∈ ys, values u.2.1 u.2.2 ≠ [] := by
    simp only [present,List.all_eq_true,Bool.not_eq_true]
    exact forall_congr' fun u => forall_congr' fun _ => by cases values u.2.1 u.2.2 <;> simp [List.isEmpty]
  rw [cov]
  constructor
  · intro ok
    refine ⟨fun u g => ((proper ..).mp (ok u g).choose_spec.2).1,?_⟩
    intro y n m
    obtain ⟨u,g,h⟩ := (bindMem ..).mp m
    obtain ⟨v,m,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨x,a,b⟩ := ok u g
    exact a.trans (congrArg some (((proper ..).mp b).2 n m))
  rintro ⟨all,ok⟩ u h
  have e := all u h
  have found : ∃ n, n ∈ values u.2.1 u.2.2 := by
    cases eq : values u.2.1 u.2.2 with
    | nil => contradiction
    | cons n _ => exact ⟨n,by simp⟩
  obtain ⟨n,m⟩ := found
  have hit (v) (g : v ∈ values u.2.1 u.2.2) : read u.1 = some v :=
    ok _ _ ((bindMem ..).mpr ⟨u,h,List.mem_map.mpr ⟨v,g,rfl⟩⟩)
  exact ⟨n,hit n m,(proper ..).mpr ⟨e,fun v g => Option.some.inj ((hit n m).symm.trans (hit v g))⟩⟩

end Obligations.Audit.BookSourceOrders
