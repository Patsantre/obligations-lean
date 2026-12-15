import Audit.BookPriorityClaimRoutes
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

structure Observation (n : Nat) where
  day : Nat
  route : Direction n

def allows (r : Direction n) (i : Fin n) : Bool :=
  match r with
  | .free => false
  | .one j => decide (i = j)
  | .competing => true

variable (t : Terms n) (pool : List (Demand n)) (obs : List (Observation n))

def permitted (d : Demand n) := obs.all fun o =>
  !d.effectiveBy t o.day || allows o.route d.claimant

def maximal := pool.filter (permitted t obs)

def explains (ds : List (Demand n)) :=
  (∀ d ∈ ds, d ∈ pool) ∧ ∀ o ∈ obs, direction t ds o.day = o.route

theorem included {ds : List (Demand n)} (h : explains t pool obs ds) :
    ∀ d ∈ ds, d ∈ maximal t pool obs := by
  intro d m
  refine List.mem_filter.mpr ⟨h.1 d m,List.all_eq_true.mpr ?_⟩
  intro o u
  by_cases a : d.effectiveBy t o.day = true
  · have seen : active t ds o.day d.claimant := ⟨d,m,a,rfl⟩
    have e := h.2 o u
    cases v : o.route with
    | free => exact False.elim ((free_iff _ _ _).mp (e.trans v) ⟨_,seen⟩)
    | one i =>
      have x := ((one_iff _ _ _ i).mp (e.trans v)).2 _ seen
      simp [v,allows,x]
    | competing => simp [v,allows]
  simp [a]

theorem restricted (o : Observation n) (m : o ∈ obs) (i : Fin n)
    (h : active t (maximal t pool obs) o.day i) : allows o.route i = true := by
  obtain ⟨d,u,e,rfl⟩ := h
  have v := List.all_eq_true.mp (List.mem_filter.mp u).2 o m
  simpa [e] using v

theorem common_history :
    (∃ ds, explains t pool obs ds) ↔
      ∀ o ∈ obs, direction t (maximal t pool obs) o.day = o.route := by
  constructor
  · rintro ⟨ds,h⟩ o m
    have monotone (i : Fin n) : active t ds o.day i → active t (maximal t pool obs) o.day i := by
      rintro ⟨d,u,a,c⟩
      exact ⟨d,included t pool obs h d u,a,c⟩
    have e := h.2 o m
    have bound := restricted t pool obs o m
    cases v : o.route with
    | free =>
      rw [free_iff]
      rintro ⟨i,u⟩
      have := bound i u
      simp [v,allows] at this
    | one i =>
      rw [one_iff]
      refine ⟨monotone _ ((one_iff _ _ _ i).mp (e.trans v)).1,?_⟩
      intro j u
      simpa [v,allows] using bound j u
    | competing =>
      obtain ⟨i,j,a,b,c⟩ := (competing_iff _ _ _).mp (e.trans v)
      exact (competing_iff _ _ _).mpr ⟨i,j,monotone i a,monotone j b,c⟩
  intro h
  exact ⟨_,⟨fun _ m => (List.mem_filter.mp m).1,h⟩⟩

def feasible := obs.all (fun o => decide (direction t (maximal t pool obs) o.day = o.route))

theorem feasible_iff : feasible t pool obs = true ↔ ∃ ds, explains t pool obs ds := by
  rw [common_history]
  simp [feasible,List.all_eq_true]

end Obligations.Audit.BookPriorityClaim
