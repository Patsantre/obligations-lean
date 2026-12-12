import Audit.ReturnCapacity

namespace Obligations.Audit.OwnRecords
open IndependentGuarantee.Cover ReturnCapacity
variable {K V : Type} [DecidableEq K] [DecidableEq V]

abbrev Rows (K V : Type) := List (K × V)

def add (x : K × V) (seen : Rows K V) : Except Issue (ForInStep (Rows K V)) :=
  match seen.lookup x.1 with
  | none => .ok (.yield (x :: seen))
  | some prior => if prior != x.2 then .error .conflictingRecord else .ok (.yield seen)

def normalize (xs : Rows K V) : Except Issue (Rows K V) := do
  let mut seen := []
  for (id,row) in xs do
    if let some prior := seen.lookup id then
      if prior != row then throw .conflictingRecord
    else seen := (id,row) :: seen
  return seen

theorem loop (xs : Rows K V) :
    normalize xs = (List.forIn.loop add xs []).bind (fun ys => .ok ys) := by
  unfold normalize
  change (List.forIn.loop (m := Except Issue) _ xs ([] : Rows K V)).bind _ = _
  congr 2
  funext x a
  obtain ⟨i,u⟩ := x
  unfold add
  dsimp only
  cases a.lookup i with
  | none => rfl
  | some v => cases e : (v != u) <;> simp [e] <;> rfl

theorem found (xs : Rows K V) (k : K) (v : V) (h : xs.lookup k = some v) : (k,v) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨i,u⟩ := x
    by_cases e : k = i
    · simp [List.lookup,e] at h
      simp [e,h]
    · simp [List.lookup,(beq_eq_false_iff_ne ..).mpr e] at h
      exact .tail _ (ih h)

theorem fresh (xs : Rows K V) (k : K) (h : xs.lookup k = none) :
    k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨i,u⟩ := x
    by_cases e : k = i
    · simp [List.lookup,e] at h
    · simp [List.lookup,(beq_eq_false_iff_ne ..).mpr e] at h
      simp [e,ih h]

theorem kept (xs ys : Rows K V) (h : normalize xs = .ok ys) :
    distinct (ys.map Prod.fst) ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  have aux (rs acc : Rows K V) (d : distinct (acc.map Prod.fst))
      (ok : List.forIn.loop add rs acc = .ok ys) :
      distinct (ys.map Prod.fst) ∧ ∀ x, x ∈ ys ↔ x ∈ rs ∨ x ∈ acc := by
    induction rs generalizing acc with
    | nil =>
      change Except.ok _ = _ at ok
      cases ok
      exact ⟨d,by simp⟩
    | cons r rs ih =>
      rw [List.forIn.loop] at ok
      cases e : acc.lookup r.1 with
      | none =>
        have step : add r acc = .ok (.yield (r :: acc)) := by simp [add,e]
        rw [step] at ok
        obtain ⟨u,m⟩ := ih (r :: acc) ⟨fresh _ _ e,d⟩ ok
        exact ⟨u,fun x => by simp [m,or_assoc,or_left_comm]⟩
      | some v =>
        by_cases eq : v = r.2
        · have step : add r acc = .ok (.yield acc) := by simp [add,e,eq]
          rw [step] at ok
          obtain ⟨u,m⟩ := ih acc d ok
          have mem : r ∈ acc := by subst v; exact found _ _ _ e
          refine ⟨u,fun x => ?_⟩
          rw [m,List.mem_cons]
          constructor
          · exact fun g => g.imp Or.inr id
          · rintro ((rfl | s) | s)
            · exact Or.inr mem
            · exact Or.inl s
            · exact Or.inr s
        · have step : add r acc = .error .conflictingRecord := by simp [add,e,eq]
          rw [step] at ok
          contradiction
  rw [loop] at h
  cases e : List.forIn.loop add xs [] with
  | error err => simp [e,Except.bind] at h
  | ok z =>
    simp [e,Except.bind] at h
    subst z
    simpa using aux xs [] trivial e

end Obligations.Audit.OwnRecords
