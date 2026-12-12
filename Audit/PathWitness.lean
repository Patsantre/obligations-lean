import Audit.RegistrySearch

namespace Obligations.Audit.PathWitness
open BinaryReports PathSearch ParagraphFields RegistryPaths

variable {I K : Type} {V : K → Type}

/-- Проверяем достижимость до противоположностей уже выбранных строк
и до противоположности самой новой строки. -/
def allow (table : Node I → Node I → Bool) (chosen : List (Node I)) (p : Node I) :=
  !(table p (opposite p) || chosen.any fun q => table p (opposite q))

def select (table : Node I → Node I → Bool) : List I → List (Node I)
  | [] => []
  | i :: ids =>
    let chosen := select table ids
    let p := (i,false)
    (if allow table chosen p then p else opposite p) :: chosen

variable (rows : Node I → Report K V) (table : Node I → Node I → Bool)
  (exact : ∀ p q, table p q = true ↔ Path rows p q)

theorem allowed (xs : List (Node I)) (p : Node I)
    (ok : Safe rows (fun q => q ∈ xs)) :
    allow table xs p = true ↔ Safe rows (fun q => q ∈ p :: xs) := by
  simp only [List.mem_cons]
  rw [safe_extend rows _ ok]
  have no (x y) : table x y = false ↔ ¬ Path rows x y := by
    rw [← exact x y]
    cases table x y <;> simp
  have clear : (xs.any fun q => table p (opposite q)) = false ↔
      ∀ q ∈ xs, ¬ Path rows p (opposite q) := by
    clear ok
    induction xs with
    | nil => simp
    | cons h t ih =>
      rw [List.forall_mem_cons,← ih]
      simp [no]
  simp [allow,clear,no]

theorem selected (ids : List I) (free : ¬ Cycle rows) :
    Safe rows (fun q => q ∈ select table ids) ∧ ∀ i ∈ ids, ∃ b, (i,b) ∈ select table ids := by
  induction ids with
  | nil => simp [select,Safe]
  | cons i ids ih =>
    obtain ⟨ok,all⟩ := ih
    rw [select]
    constructor
    · by_cases h : allow table (select table ids) (i,false) = true
      · simp only [if_pos h]
        exact (allowed rows table exact _ _ ok).mp h
      · simp only [if_neg h]
        have bad := mt (allowed rows table exact _ _ ok).mpr h
        simp only [List.mem_cons] at bad ⊢
        exact (safe_add rows free _ ok (i,false)).resolve_left bad
    · intro j m
      rcases List.mem_cons.mp m with rfl | m
      · dsimp only; split
        · exact ⟨false,.head _⟩
        · exact ⟨true,.head _⟩
      · obtain ⟨b,h⟩ := all j m
        exact ⟨b,.tail _ h⟩

def overlay : List (Node I) → Report K V
  | [] => fun _ => none
  | p :: ps => fun k => (rows p k).orElse fun _ => overlay ps k

theorem overlay_source (xs : List (Node I)) (k : K) (v : V k) (h : overlay rows xs k = some v) :
    ∃ p ∈ xs, rows p k = some v := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    cases e : rows p k with
    | some x =>
      simp [overlay,e,Option.orElse] at h
      exact ⟨p,.head _,h ▸ e⟩
    | none =>
      obtain ⟨q,m,w⟩ := ih (by simpa [overlay,e,Option.orElse] using h)
      exact ⟨q,.tail _ m,w⟩

theorem overlay_preserves (xs : List (Node I)) (ok : Safe rows (fun q => q ∈ xs))
    (p : Node I) (m : p ∈ xs) (k : K) (v : V k) (h : rows p k = some v) :
    overlay rows xs k = some v := by
  induction xs with
  | nil => contradiction
  | cons q qs ih =>
    cases e : rows q k with
    | none =>
      rcases List.mem_cons.mp m with rfl | inside
      · rw [e] at h; contradiction
      · have tail : Safe rows (fun x => x ∈ qs) :=
          fun x hx y hy => ok x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)
        simpa [overlay,e,Option.orElse] using ih tail inside
    | some y =>
      have eq : v = y := Classical.byContradiction fun ne =>
        ok p m q (List.Mem.head _) (.edge k v y h (by simpa using e) ne)
      simp [overlay,e,Option.orElse,eq]

def first (test : α → Option β) : List α → Option β
  | [] => none
  | x :: xs => match test x with
    | some v => some v
    | none => first test xs

theorem first_ok (test : α → Option β) (xs : List α) (v : β) (ok : first test xs = some v) :
    ∃ x ∈ xs, test x = some v := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases h : test x with
    | some y =>
      simp [first,h] at ok
      exact ⟨x,.head _,ok ▸ h⟩
    | none =>
      obtain ⟨z,m,w⟩ := ih (by simpa [first,h] using ok)
      exact ⟨z,.tail _ m,w⟩

theorem first_some (test : α → Option β) (xs : List α) :
    (first test xs).isSome = xs.any (fun x => (test x).isSome) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [first,h,ih]

variable [DecidableEq I] [∀ k, DecidableEq (V k)]
  (nodes : List (Node I)) (keys : List K) (options : I → List (Pair K V))

def branch : List I → (I → Pair K V) → Option (I → Pair K V)
  | [],f => if conflict nodes keys (graph f) then none else some f
  | i :: ids,f => first (fun pair => branch ids (fun j => if j = i then pair else f j)) (options i)

theorem found (ids : List I) (f : I → Pair K V) :
    (branch nodes keys options ids f).isSome = visit nodes keys options ids f := by
  induction ids generalizing f with
  | nil => simp only [branch,visit]; cases conflict nodes keys (graph f) <;> rfl
  | cons i ids ih => simp only [branch,first_some,ih,visit]

theorem branch_ok (ids : List I) (f choice : I → Pair K V)
    (ok : branch nodes keys options ids f = some choice) :
    conflict nodes keys (graph choice) = false ∧
    (∀ i ∈ ids, choice i ∈ options i) ∧ (∀ i, i ∉ ids → choice i = f i) := by
  induction ids generalizing f with
  | nil =>
    rw [branch] at ok
    split at ok
    · contradiction
    · rename_i h
      cases ok
      simp_all
  | cons i ids ih =>
    obtain ⟨pair,m,run⟩ := first_ok _ (options i) _ (show first (fun pair =>
      branch nodes keys options ids (fun j => if j = i then pair else f j)) (options i) =
        some choice from ok)
    obtain ⟨free,mem,same⟩ := ih _ run
    refine ⟨free,List.forall_mem_cons.mpr ⟨?_,mem⟩,?_⟩
    · by_cases inside : i ∈ ids
      · exact mem _ inside
      · simpa [same i inside] using m
    · intro j missing
      simp only [List.mem_cons,not_or] at missing
      simpa [missing.1] using same j missing.2

def locate (chosen : List (Node I)) (i : I) := decide ((i,true) ∈ chosen)

theorem located (chosen : List (Node I)) (i : I) (hit : ∃ b, (i,b) ∈ chosen) :
    (i,locate chosen i) ∈ chosen := by
  unfold locate
  by_cases h : (i,true) ∈ chosen
  · simp [h]
  · obtain ⟨b,hb⟩ := hit
    cases b
    · simpa [h] using hb
    · contradiction

def complete (fallback : Outcome K V) (line : Report K V) : Outcome K V :=
  fun k => (line k).getD (fallback k)

theorem realize (ids : List I) (cover : ∀ i, i ∈ ids)
    (fields : ∀ k, k ∈ keys) (all : ∀ p, p ∈ nodes)
    (fallback : Outcome K V) (choice : I → Pair K V)
    (ok : branch nodes keys options ids (fun _ _ _ => none) = some choice) :
    let chosen := select (reach nodes keys (graph choice)) ids
    let report := overlay (graph choice) chosen
    ∀ i, choice i ∈ options i ∧
      extendsReport (complete fallback report) (choice i (locate chosen i)) := by
  obtain ⟨free,mem,_⟩ := branch_ok _ _ _ _ _ _ ok
  have no : ¬ Cycle (graph choice) := fun c => by
    have eq := (conflict_iff _ _ _ all fields).mpr c
    rw [free] at eq
    contradiction
  obtain ⟨safe,hits⟩ := selected _ _ (reach_iff nodes keys _ all fields) ids no
  intro chosen report i
  refine ⟨mem i (cover i),?_⟩
  intro k v h
  have set : report k = some v :=
    overlay_preserves _ chosen safe _ (located _ i (hits i (cover i))) k v h
  simp [complete,set]

end Obligations.Audit.PathWitness
