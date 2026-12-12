import Audit.RegistryPaths

namespace Obligations.Audit.PathSearch
open ParagraphFields BinaryReports RegistryPaths LocalVariants Consistency

section Closure
variable {X : Type} [DecidableEq X]

private def cache {Y : Type} (f : X → Y) : List X → X → Y
  | [] => f
  | x :: xs =>
    let val := f x
    let tail := cache f xs
    fun y => if y = x then val else tail y

private theorem cache_eq {Y : Type} (f : X → Y) (xs : List X) : cache f xs = f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext y
    by_cases h : y = x <;> simp [cache,h,ih]

variable (nodes : List X) (edge : X → X → Bool)

/-- Замыкание по промежуточным вершинам. Сохраняем таблицу предыдущего шага. -/
def close : List X → X → X → Bool
  | [] => edge
  | t :: ts =>
    let old := close ts
    cache (fun x => cache (fun y => old x y || (old x t && old t y)) nodes) nodes

private theorem step (t : X) (ts : List X) (x y : X) :
    close nodes edge (t :: ts) x y = true ↔
      close nodes edge ts x y = true ∨
      close nodes edge ts x t = true ∧ close nodes edge ts t y = true := by
  simp only [close,cache_eq,Bool.or_eq_true,Bool.and_eq_true]

theorem direct (ts : List X) (x y : X) (ok : edge x y = true) :
    close nodes edge ts x y = true := by
  induction ts with
  | nil => exact ok
  | cons _ _ ih => exact (step ..).mpr (.inl ih)

theorem join (ts : List X) (x z y : X) (m : z ∈ ts)
    (l : close nodes edge ts x z = true) (r : close nodes edge ts z y = true) :
    close nodes edge ts x y = true := by
  induction ts generalizing x y with
  | nil => contradiction
  | cons t ts ih =>
    rw [step] at l r ⊢
    rcases List.mem_cons.mp m with eq | inside
    · subst t
      exact .inr ⟨l.elim id And.left,r.elim id And.right⟩
    · rcases l with one|⟨a,c⟩ <;> rcases r with two|⟨b,d⟩
      · exact .inl (ih _ _ inside one two)
      · exact .inr ⟨ih _ _ inside one b,d⟩
      · exact .inr ⟨a,ih _ _ inside c two⟩
      · exact .inr ⟨a,d⟩
end Closure

variable {I K : Type} {V : K → Type} [DecidableEq I] [∀ k, DecidableEq (V k)]
  (nodes : List (Node I)) (keys : List K) (rows : Node I → Report K V)

def clash (p q : Node I) := keys.any fun k =>
  match rows p k, rows (opposite q) k with
  | some x,some y => decide (x ≠ y)
  | _,_ => false

def reach := close nodes (clash keys rows) nodes

theorem reach_iff (all : ∀ p, p ∈ nodes) (fields : ∀ k, k ∈ keys) (p q : Node I) :
    reach nodes keys rows p q = true ↔ Path rows p q := by
  unfold reach
  constructor
  · generalize nodes = ts
    have sound (us : List (Node I)) (x y : Node I)
        (hit : close ts (clash keys rows) us x y = true) : Path rows x y := by
      induction us generalizing x y with
      | nil =>
        change clash keys rows x y = true at hit
        obtain ⟨k,_,diff⟩ := List.any_eq_true.mp hit
        cases a : rows x k <;> cases b : rows (opposite y) k <;> simp [a,b] at diff
        exact .edge k _ _ a b diff
      | cons t us ih =>
        rcases (step ..).mp hit with h | ⟨l,r⟩
        · exact ih _ _ h
        · exact .trans (ih _ _ l) (ih _ _ r)
    exact sound ts p q
  · intro path
    induction path with
    | edge k x y l r diff =>
      apply direct
      exact List.any_eq_true.mpr ⟨k,fields k,by simp [l,r,diff]⟩
    | trans _ _ left right => exact join _ _ _ _ _ _ (all _) left right

def conflict :=
  let table := reach nodes keys rows
  nodes.any fun p => table p (opposite p) && table (opposite p) p

theorem conflict_iff (all : ∀ p, p ∈ nodes) (fields : ∀ k, k ∈ keys) :
    conflict nodes keys rows = true ↔ Cycle rows := by
  simp only [conflict,List.any_eq_true,Bool.and_eq_true,reach_iff nodes keys rows all fields,all,true_and,Cycle]

variable (options : I → List (Pair K V))

def visit : List I → (I → Pair K V) → Bool
  | [],f => !conflict nodes keys (graph f)
  | i :: ids,f => (options i).any fun pair => visit ids (fun j => if j = i then pair else f j)

theorem visit_iff (all : ∀ p, p ∈ nodes) (fields : ∀ k, k ∈ keys) (ids : List I) (f : I → Pair K V) :
    visit nodes keys options ids f = true ↔
      ∃ choice : I → Pair K V, (∀ i ∈ ids, choice i ∈ options i) ∧
        (∀ i, i ∉ ids → choice i = f i) ∧ ¬ Cycle (graph choice) := by
  induction ids generalizing f with
  | nil =>
    have eq : visit nodes keys options [] f = true ↔ ¬ Cycle (graph f) := by
      rw [← conflict_iff nodes keys _ all fields,visit]
      cases conflict nodes keys (graph f) <;> simp
    rw [eq]
    constructor
    · exact fun no => ⟨f,by simp,fun _ _ => rfl,no⟩
    · rintro ⟨c,_,same,no⟩
      have h : c = f := funext fun i => same i (by simp)
      exact h ▸ no
  | cons i ids ih =>
    rw [visit,List.any_eq_true]
    constructor
    · rintro ⟨pair,m,run⟩
      obtain ⟨c,mem,same,no⟩ := (ih _).mp run
      refine ⟨c,List.forall_mem_cons.mpr ⟨?_,mem⟩,?_,no⟩
      · by_cases inside : i ∈ ids
        · exact mem _ inside
        · simpa [same i inside] using m
      · intro j missing
        simp only [List.mem_cons,not_or] at missing
        simpa [missing.1] using same j missing.2
    · rintro ⟨c,mem,same,no⟩
      refine ⟨c i,mem _ (.head _),(ih _).mpr ⟨c,fun j m => mem j (.tail _ m),?_,no⟩⟩
      intro j missing
      by_cases eq : j = i
      · simp [eq]
      · simp [eq,same j (by simp [eq,missing])]

def search (ids : List I) :=
  visit nodes keys options ids (fun _ _ _ => none)

theorem verified {H R : Type} (a : Assessment H R) (uses : I → Use H R K V)
    (fallback : Outcome K V) (menus : ∀ i, Menu (uses i) a (options i)) (ids : List I)
    (all : ∀ p, p ∈ nodes) (fields : ∀ k, k ∈ keys) (cover : ∀ i, i ∈ ids) :
    search nodes keys options ids = true ↔ ∃ o, ∀ i, accepts (uses i) a o := by
  rw [search,visit_iff nodes keys options all fields,registry_iff a uses fallback options menus]
  exact ⟨fun ⟨c,m,_,no⟩ => ⟨c,fun i => m i (cover i),no⟩,
    fun ⟨c,m,no⟩ => ⟨c,fun i _ => m i,fun i h => False.elim (h (cover i)),no⟩⟩

end Obligations.Audit.PathSearch
