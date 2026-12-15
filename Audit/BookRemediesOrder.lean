import Audit.BookRemediesBinding
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

/- Реконструкция для сообщений одной группы с неизвестной очерёдностью.
Вне группы ранее установленный порядок не меняется. -/
variable {P : Type} (a : Alternative P) [DecidablePred a.available]

inductive Reorder {X : Type} : List X → List X → Prop where
  | keep (xs : List X) : Reorder xs xs
  | front (x : X) {xs ys} : Reorder xs ys → Reorder (x::xs) (x::ys)
  | swap (x y : X) (xs : List X) : Reorder (x::y::xs) (y::x::xs)
  | chain {xs ys zs} : Reorder xs ys → Reorder ys zs → Reorder xs zs

theorem same_items {X : Type} {xs ys : List X} (h : Reorder xs ys) (x : X) :
    x ∈ xs ↔ x ∈ ys := by
  induction h with
  | keep => exact Iff.rfl
  | front _ _ ih => simp only [List.mem_cons,ih]
  | swap => simp only [List.mem_cons, or_left_comm]
  | chain _ _ ih hj => exact ih.trans hj

theorem promote {X : Type} (xs : List X) (x : X) (mem : x ∈ xs) :
    ∃ ys, Reorder xs (x::ys) := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with e|m
    · subst y; exact ⟨_,.keep _⟩
    obtain ⟨zs,h⟩ := ih m
    exact ⟨_,.chain (.front y h) (.swap y x zs)⟩

theorem origin (ns : List (Notice P)) (p : P) (yes : first a ns = some p) :
    ∃ n ∈ ns, eligible a n ∧ n.item = p := by
  induction ns with
  | nil => cases yes
  | cons n ns ih =>
    by_cases h : eligible a n
    · rw [first,if_pos h] at yes
      exact ⟨n,by simp,h,Option.some.inj yes⟩
    rw [first,if_neg h] at yes
    obtain ⟨m,mem,good,e⟩ := ih yes
    exact ⟨m,List.mem_cons.mpr (.inr mem),good,e⟩

def reachable (ns : List (Notice P)) (p : P) :=
  ∃ ys, Reorder ns ys ∧ first a ys = some p

theorem reachable_exact (ns : List (Notice P)) (p : P) :
    reachable a ns p ↔ ∃ n ∈ ns, eligible a n ∧ n.item = p := by
  constructor
  · rintro ⟨ys,h,e⟩
    obtain ⟨n,m,g,r⟩ := origin a ys p e
    exact ⟨n,(same_items h n).mpr m,g,r⟩
  rintro ⟨n,m,g,rfl⟩
  obtain ⟨ys,h⟩ := promote ns n m
  exact ⟨_,h,by rw [first,if_pos g]⟩

theorem gap_exact (ns : List (Notice P)) :
    (∃ xs ys, Reorder ns xs ∧ Reorder ns ys ∧ first a xs ≠ first a ys) ↔
      ∃ n ∈ ns, ∃ m ∈ ns, eligible a n ∧ eligible a m ∧ n.item ≠ m.item := by
  constructor
  · rintro ⟨xs,ys,h,k,ne⟩
    have eq : first a xs = none ↔ first a ys = none := by
      rw [absent,absent]
      exact ⟨fun f n hn => f n ((same_items h n).mp ((same_items k n).mpr hn)),
        fun f n hn => f n ((same_items k n).mp ((same_items h n).mpr hn))⟩
    cases ex : first a xs with
    | none => exact False.elim (ne (ex.trans (eq.mp ex).symm))
    | some p =>
      cases ey : first a ys with
      | none => exact False.elim (ne ((eq.mpr ey).trans ey.symm))
      | some q =>
        obtain ⟨n,mn,g,rfl⟩ := (reachable_exact a ns p).mp ⟨_,h,ex⟩
        obtain ⟨m,mm,f,rfl⟩ := (reachable_exact a ns q).mp ⟨_,k,ey⟩
        exact ⟨n,mn,m,mm,g,f,fun e => ne (ex.trans ((congrArg some e).trans ey.symm))⟩
  rintro ⟨n,mn,m,mm,g,f,ne⟩
  obtain ⟨xs,h,ex⟩ := (reachable_exact a ns _).mpr ⟨n,mn,g,rfl⟩
  obtain ⟨ys,k,ey⟩ := (reachable_exact a ns _).mpr ⟨m,mm,f,rfl⟩
  exact ⟨xs,ys,h,k,by rw [ex,ey]; exact fun e => ne (Option.some.inj e)⟩

end Obligations.Audit.BookRemedies
