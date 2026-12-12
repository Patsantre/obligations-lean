import Audit.PublicActRegister

namespace Obligations.Audit.EvidenceCopies

/-- Один ключ обозначает одно событие. Источник может не знать его результата. -/
structure Entry (D A V : Type) where
  key : D
  body : A
  value : Option V
  deriving DecidableEq

variable {D A V : Type}
abbrev Rows (D A V : Type) := List (Entry D A V)

def Covers (y x : Entry D A V) :=
  y.key = x.key ∧ y.body = x.body ∧ (x.value = none ∨ y.value = x.value)

def Coherent (xs : Rows D A V) :=
  ∀ x ∈ xs, ∀ y ∈ xs, x.key = y.key →
    x.body = y.body ∧ (x.value = none ∨ y.value = none ∨ x.value = y.value)

def Separate : Rows D A V → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y.key ≠ x.key) ∧ Separate xs

variable [DecidableEq D]

def unique : Rows D A V → Rows D A V
  | [] => []
  | x::xs => if xs.any (fun y => y.key == x.key) then unique xs else x :: unique xs

def strongest (xs : Rows D A V) := xs.filter fun x =>
  x.value.isSome || !(xs.any fun y => y.key == x.key && y.value.isSome)

def compact (xs : Rows D A V) := unique (strongest xs)

theorem origin (xs : Rows D A V) (x : Entry D A V) (mem : x ∈ unique xs) : x ∈ xs := by
  induction xs with
  | nil => exact mem
  | cons y ys ih =>
    rw [unique] at mem
    split at mem
    · exact .tail _ (ih mem)
    · cases mem with
      | head => exact .head _
      | tail _ m => exact .tail _ (ih m)

theorem separate (xs : Rows D A V) : Separate (unique xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih
    rename_i h
    refine ⟨?_,ih⟩
    intro y hy eq
    exact h (List.any_eq_true.mpr ⟨y,origin xs y hy,by simp [eq]⟩)

theorem retained (xs : Rows D A V) (x : Entry D A V) (mem : x ∈ xs) :
    ∃ y ∈ unique xs, y.key = x.key := by
  induction xs generalizing x with
  | nil => cases mem
  | cons z zs ih =>
    rw [unique]
    split
    · rename_i h
      cases mem with
      | head =>
        obtain ⟨y,hy,eq⟩ := List.any_eq_true.mp h
        obtain ⟨w,hw,e⟩ := ih y hy
        exact ⟨w,hw,e.trans (eq_of_beq eq)⟩
      | tail _ hx => exact ih x hx
    · cases mem with
      | head => exact ⟨_,.head _,rfl⟩
      | tail _ hx =>
        obtain ⟨y,hy,eq⟩ := ih x hx
        exact ⟨y,.tail _ hy,eq⟩

theorem single (xs : Rows D A V) (ok : Separate xs) (x y : Entry D A V)
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : x.key = y.key) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    cases hx with
    | head =>
      cases hy with
      | head => rfl
      | tail _ m => exact False.elim (ok.1 y m eq.symm)
    | tail _ m =>
      cases hy with
      | head => exact False.elim (ok.1 x m eq)
      | tail _ n => exact ih ok.2 m n

theorem source (xs : Rows D A V) (x : Entry D A V) (mem : x ∈ compact xs) : x ∈ xs :=
  (List.mem_filter.mp (origin _ x mem)).1

theorem covers (xs : Rows D A V) (ok : Coherent xs) (x : Entry D A V) (hx : x ∈ xs) :
    ∃ y ∈ compact xs, Covers y x := by
  have someKey : ∃ z ∈ strongest xs, z.key = x.key := by
    cases h : xs.any (fun y => y.key == x.key && y.value.isSome) with
    | false => exact ⟨x,List.mem_filter.mpr ⟨hx,by simp [h]⟩,rfl⟩
    | true =>
      obtain ⟨z,hz,a⟩ := List.any_eq_true.mp h
      obtain ⟨k,v⟩ := Bool.and_eq_true _ _ |>.mp a
      exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [v]⟩,eq_of_beq k⟩
  obtain ⟨z,hz,eq⟩ := someKey
  obtain ⟨y,hy,e⟩ := retained _ z hz
  have k := e.trans eq
  obtain ⟨body,val⟩ := ok y (source xs y hy) x hx k
  refine ⟨y,hy,k,body,?_⟩
  rcases val with noneY|noneX|same
  · have kept := (List.mem_filter.mp (origin _ y hy)).2
    by_cases h : x.value = none
    · exact .inl h
    have present : x.value.isSome := by cases a : x.value <;> simp_all
    have seen : xs.any (fun z => z.key == y.key && z.value.isSome) :=
      List.any_eq_true.mpr ⟨x,hx,by simp [k,present]⟩
    simp [noneY,seen] at kept
  · exact .inl noneX
  · exact .inr same

theorem preserves (xs : Rows D A V) (ok : Coherent xs) (p : Entry D A V → Prop)
    (weaken : ∀ x y, Covers y x → p y → p x) :
    (∀ x ∈ compact xs, p x) ↔ ∀ x ∈ xs, p x := by
  constructor
  · intro all x hx
    obtain ⟨y,hy,h⟩ := covers xs ok x hx
    exact weaken x y h (all y hy)
  exact fun all x hx => all x (source xs x hx)

def Fits (xs : Rows D A V) (f : D → Option (Entry D A V)) :=
  ∀ x ∈ xs, ∃ y, f x.key = some y ∧ Covers y x

def find (key : D) : Rows D A V → Option (Entry D A V)
  | [] => none
  | x::xs => if x.key = key then some x else find key xs

theorem read (xs : Rows D A V) (ok : Separate xs) (x : Entry D A V) (mem : x ∈ xs) :
    find x.key xs = some x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    cases mem with
    | head => simp [find]
    | tail _ h =>
      have diff := Ne.symm (ok.1 x h)
      simp [find,diff,ih ok.2 h]

theorem lookup (xs : Rows D A V) (ok : Coherent xs) :
    Fits xs (fun key => find key (compact xs)) := by
  intro x hx
  obtain ⟨y,hy,proof⟩ := covers xs ok x hx
  exact ⟨y,by rw [← proof.1]; exact read _ (separate _) y hy,proof⟩

theorem consistent_iff (xs : Rows D A V) : Coherent xs ↔ ∃ f, Fits xs f := by
  constructor
  · intro ok
    exact ⟨_,lookup xs ok⟩
  · rintro ⟨f,fit⟩ x hx y hy k
    obtain ⟨u,hu,_,bu,vu⟩ := fit x hx
    obtain ⟨v,hv,_,bv,vv⟩ := fit y hy
    rw [k,hv] at hu
    cases Option.some.inj hu
    refine ⟨bu.symm.trans bv,?_⟩
    rcases vu with a|a
    · exact .inl a
    rcases vv with b|b
    · exact .inr (.inl b)
    exact .inr (.inr (a.symm.trans b))

variable [DecidableEq A] [DecidableEq V]

def check (xs : Rows D A V) := xs.all fun x => xs.all fun y =>
  decide (x.key = y.key → x.body = y.body ∧
    (x.value = none ∨ y.value = none ∨ x.value = y.value))

theorem check_exact (xs : Rows D A V) : check xs = true ↔ Coherent xs := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,Coherent]

theorem rejected (xs : Rows D A V) :
    check xs = false ↔ ¬ ∃ f, Fits xs f := by
  rw [← consistent_iff,← check_exact]
  cases check xs <;> simp

theorem duplicate (xs : Rows D A V) (x : Entry D A V) (hx : x ∈ xs) :
    compact (x::xs) = compact xs := by
  have same (y : Entry D A V) :
      (x::xs).any (fun z => z.key == y.key && z.value.isSome) =
      xs.any (fun z => z.key == y.key && z.value.isSome) := by
    cases h : (x.key == y.key && x.value.isSome) with
    | false => simp [List.any,h]
    | true =>
      have yes : xs.any (fun z => z.key == y.key && z.value.isSome) = true :=
        List.any_eq_true.mpr ⟨x,hx,h⟩
      simp [List.any,h,yes]
  unfold compact strongest
  simp only [same,List.filter]
  split
  · rename_i h
    rw [unique,if_pos]
    exact List.any_eq_true.mpr ⟨x,List.mem_filter.mpr ⟨hx,h⟩,by simp⟩
  · rfl

theorem repeated_check (xs : Rows D A V) (x : Entry D A V) (hx : x ∈ xs) :
    check (x::xs) = check xs := by
  have mem (y : Entry D A V) : y ∈ x::xs ↔ y ∈ xs :=
    ⟨fun h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hx) id,fun h => .tail _ h⟩
  have eq : check (x::xs) = true ↔ check xs = true := by
    simp only [check_exact,Coherent,mem]
  cases a : check (x::xs) <;> cases b : check xs <;> simp_all

end Obligations.Audit.EvidenceCopies
