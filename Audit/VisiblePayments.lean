import Obligations.ClaimTransferPayment

namespace Obligations.Audit.VisiblePayments
open ClaimTransfer
open Surety (Moment)
variable {K E : Type}

theorem inserted (x r : Entry K E) (rows : List (Entry K E)) :
    x ∈ insertRow r rows ↔ x = r ∨ x ∈ rows := by
  induction rows with
  | nil => simp [insertRow]
  | cons y ys ih =>
    rw [insertRow]
    split <;> simp [ih,or_left_comm]

private theorem located (f : α → Bool) (x : α) (xs : List α) (h : xs.find? f = some x) :
    x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases test : f y <;> simp [List.find?,test] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact h ▸ List.Mem.head _

variable [DecidableEq K] [DecidableEq E] (right : K) (opening cut : Moment) (inc : Bool)

def visible (r : Entry K E) :=
  r.right = right ∧ cut.before r.time = false ∧
    (opening.before r.time = true ∨ (inc = true ∧ opening = r.time))

private def collect (rows start : List (Entry K E)) : Except Issue (List (Entry K E)) := do
  let mut result := start
  for r in rows do
    if r.right = right && !cut.before r.time && (opening.before r.time || (inc && opening == r.time)) then
      if let some seen := result.find? (fun x => x.id = r.id) then
        if seen != r then throw .conflict
      else
        if result.any (fun x => x.time = r.time) then throw .ambiguousOrder
        result := insertRow r result
  return result

private theorem absent (f : α → Bool) (x : α) (xs : List α) (h : xs.find? f = none)
    (m : x ∈ xs) : f x = false := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases a : f y <;> simp [List.find?,a] at h
    rcases List.mem_cons.mp m with rfl | old
    · exact a
    exact ih h old

private theorem members (P : List (Entry K E) → Prop)
    (step : ∀ r rs, P rs → (∀ y ∈ rs, y.time ≠ r.time) → (∀ y ∈ rs, y.id ≠ r.id) → P (insertRow r rs)) (rows start out : List (Entry K E))
    (ok : collect right opening cut inc rows start = .ok out) (x : Entry K E) :
    (x ∈ out ↔ x ∈ start ∨ (x ∈ rows ∧ visible right opening cut inc x)) ∧ (P start → P out) := by
  induction rows generalizing start with
  | nil =>
    have eq : start = out := Except.ok.inj ok
    simp [eq]
  | cons r rs ih =>
    by_cases v : visible right opening cut inc r
    · have h : (decide (r.right = right) && !cut.before r.time &&
          (opening.before r.time || (inc && opening == r.time))) = true := by
        simpa [visible,and_assoc] using v
      cases old : start.find? (fun y => y.id = r.id) with
      | some y =>
        by_cases eq : y = r
        · subst y
          have next : collect right opening cut inc rs start = .ok out := by
            simpa only [collect,ForIn.forIn,List.forIn,List.forIn.loop,h,if_true,old,
              bne_self_eq_false, Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] using ok
          refine ⟨?_,(ih _ next).2⟩
          rw [(ih _ next).1,List.mem_cons]
          have mem := located _ _ _ old
          constructor
          · rintro (a | ⟨b,c⟩)
            · exact Or.inl a
            · exact Or.inr ⟨Or.inr b,c⟩
          · rintro (a | ⟨b | b,c⟩)
            · exact Or.inl a
            · exact Or.inl (b.symm ▸ mem)
            · exact Or.inr ⟨b,c⟩
        · simp [collect,ForIn.forIn,List.forIn,List.forIn.loop,v,visible,h,old,eq,
            bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
      | none =>
        cases clash : start.any (fun y => y.time = r.time) with
        | true =>
          simp only [collect,ForIn.forIn,List.forIn,List.forIn.loop,h,if_true,old,clash,
            bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
        | false =>
          have next : collect right opening cut inc rs (insertRow r start) = .ok out := by
            simpa only [collect,ForIn.forIn,List.forIn,List.forIn.loop,h,if_true,old,clash,
              Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure] using ok
          have fresh : ∀ y ∈ start, y.time ≠ r.time := by
            intro y m eq
            have bad : start.any (fun z => z.time = r.time) = true := List.any_eq_true.mpr ⟨y,m,by simp [eq]⟩
            exact Bool.false_ne_true (clash.symm.trans bad)
          have distinct : ∀ y ∈ start, y.id ≠ r.id := by
            intro y m
            have miss := absent _ y _ old m
            simpa using miss
          refine ⟨?_,fun a => (ih _ next).2 (step r start a fresh distinct)⟩
          rw [(ih _ next).1,inserted,List.mem_cons]
          by_cases eq : x = r <;> simp [eq,v]
    · have next : collect right opening cut inc rs start = .ok out := by
        have h : (decide (r.right = right) && !cut.before r.time &&
            (opening.before r.time || (inc && opening == r.time))) ≠ true := by
          simpa [visible,and_assoc] using v
        simpa only [collect,ForIn.forIn,List.forIn,List.forIn.loop,if_neg h,bind,Except.bind,pure,Except.pure] using ok
      refine ⟨?_,(ih _ next).2⟩
      rw [(ih _ next).1,List.mem_cons]
      by_cases eq : x = r <;> simp [eq,v]

theorem exact (rows out : List (Entry K E))
    (ok : rowsThrough right opening cut rows inc = .ok out) (x : Entry K E) :
    x ∈ out ↔ x ∈ rows ∧ visible right opening cut inc x := by
  simpa using (members right opening cut inc (fun _ => True) (by simp) rows [] out ok x).1

theorem preserves (P : List (Entry K E) → Prop) (init : P [])
    (step : ∀ r rs, P rs → (∀ y ∈ rs, y.time ≠ r.time) → P (insertRow r rs))
    (rows out : List (Entry K E)) (ok : rowsThrough right opening cut rows inc = .ok out) :
    P out := by
  cases rows with
  | nil => cases ok; exact init
  | cons r rs => exact (members right opening cut inc P (fun z zs a t _ => step z zs a t) (r :: rs) [] out ok r).2 init

theorem preservesKeys (P : List (Entry K E) → Prop) (init : P [])
    (step : ∀ r rs, P rs → (∀ y ∈ rs, y.id ≠ r.id) → P (insertRow r rs))
    (rows out : List (Entry K E)) (ok : rowsThrough right opening cut rows inc = .ok out) :
    P out := by
  cases rows with
  | nil => cases ok; exact init
  | cons r rs => exact (members right opening cut inc P (fun z zs a _ => step z zs a) (r :: rs) [] out ok r).2 init

end Obligations.Audit.VisiblePayments
