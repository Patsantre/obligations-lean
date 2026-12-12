import Audit.AllocationRegistry

/- Конфликт по одной строке интервалов на каждое применение параграфа.
Самих применений может быть бесконечно много. -/
namespace Obligations.Audit.AllocationConflict
open AllocationSearch ReturnCapacity
variable {I J : Type}

theorem peak (f : J → Nat) (seed : J) (n : Nat) (bound : ∀ j, f j ≤ n) :
    ∃ k, ∀ j, f j ≤ f k := by
  induction n with
  | zero => exact ⟨seed,fun j => Nat.le_trans (bound j) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : ∃ k, f k = n+1
    · obtain ⟨k,eq⟩ := h
      exact ⟨k,fun j => by rw [eq]; exact bound j⟩
    · apply ih
      intro j
      have ne : f j ≠ n+1 := fun e => h ⟨j,e⟩
      have v := bound j
      omega

variable (ids : List I) (total : Nat) (base : Bounds I) (row : J → Bounds I)

def Compatible (js : List J) :=
  ∃ x, Fits ids base x ∧ sum x ids = total ∧ ∀ j ∈ js, Fits ids (row j) x

theorem finite_test [DecidableEq I] (d : distinct ids) :
    (∃ x, Fits ids base x ∧ sum x ids = total ∧ ∀ j, Fits ids (row j) x) ↔
      ∀ js, js.length ≤ max 2 ids.length → Compatible ids total base row js := by
  constructor
  · rintro ⟨x,b,t,h⟩ js _
    exact ⟨x,b,t,fun j _ => h j⟩
  intro small
  by_cases populated : Nonempty J
  case neg =>
    obtain ⟨x,b,t,_⟩ := small [] (Nat.zero_le _)
    exact ⟨x,b,t,fun j => False.elim (populated ⟨j⟩)⟩
  obtain ⟨seed⟩ := populated
  let range := fun j => meet base (row j)
  have both (js : List J) (len : js.length ≤ max 2 ids.length) :
      ∃ x, sum x ids = total ∧ ∀ j ∈ js, Fits ids (range j) x := by
    obtain ⟨x,b,t,h⟩ := small js len
    exact ⟨x,t,fun j m => (meet_iff ..).mpr ⟨b,h j m⟩⟩
  have lower (i : I) : ∃ k, ∀ j, i ∈ ids → (range j).low i ≤ (range k).low i := by
    by_cases m : i ∈ ids
    · have bounded (j : J) : (range j).low i ≤ base.high i := by
        obtain ⟨x,_,h⟩ := both [j] (by simp; omega)
        have q := h j (.head _) i m
        simp only [range,meet] at *
        omega
      obtain ⟨k,h⟩ := peak _ seed _ bounded
      exact ⟨k,fun j _ => h j⟩
    · exact ⟨seed,fun _ n => False.elim (m n)⟩
  have upper (i : I) : ∃ k, ∀ j, (range k).high i ≤ (range j).high i := by
    obtain ⟨k,h⟩ := peak (fun j => base.high i - (range j).high i) seed (base.high i)
      (fun _ => Nat.sub_le ..)
    refine ⟨k,?_⟩
    intro j
    have q := h j
    simp only [range,meet] at q ⊢
    omega
  let l := fun i => (lower i).choose
  let u := fun i => (upper i).choose
  let box : Bounds I := ⟨fun i => (range (l i)).low i,fun i => (range (u i)).high i⟩
  have ok : room ids total box = true := by
    simp only [room,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨?_,?_,?_⟩
    · intro i m
      obtain ⟨x,_,h⟩ := both [l i,u i] (by simp; omega)
      exact Nat.le_trans (h _ (.head _) i m).1 (h _ (.tail _ (.head _)) i m).2
    · obtain ⟨x,eq,h⟩ := both (ids.map l) (by simp; omega)
      rw [← eq]
      exact sum_le ids box.low x (fun i m => (h _ (List.mem_map_of_mem l m) i m).1)
    · obtain ⟨x,eq,h⟩ := both (ids.map u) (by simp; omega)
      rw [← eq]
      exact sum_le ids x box.high (fun i m => (h _ (List.mem_map_of_mem u m) i m).2)
  obtain ⟨fit,eq⟩ := sufficient ids total d box ok
  have every (j : J) : Fits ids (range j) (choose ids total box) := by
    intro i m
    exact ⟨Nat.le_trans ((lower i).choose_spec j m) (fit i m).1,
      Nat.le_trans (fit i m).2 ((upper i).choose_spec j)⟩
  exact ⟨_,((meet_iff ..).mp (every seed)).1,eq,fun j => ((meet_iff ..).mp (every j)).2⟩

theorem sharp_test [DecidableEq I] (d : distinct ids) :
    (∃ x, Fits ids base x ∧ sum x ids = total ∧ ∀ j, Fits ids (row j) x) ↔
      ∀ js, js.length ≤ ids.length → Compatible ids total base row js := by
  constructor
  · rintro ⟨x,b,t,h⟩ js _
    exact ⟨x,b,t,fun j _ => h j⟩
  intro small
  cases ids with
  | nil =>
    obtain ⟨x,b,t,_⟩ := small [] (Nat.zero_le _)
    exact ⟨x,b,t,fun _ => by simp [Fits]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      obtain ⟨x,b,t,_⟩ := small [] (Nat.zero_le _)
      refine ⟨x,b,t,?_⟩
      intro j k m
      obtain ⟨y,_,eq,h⟩ := small [j] (Nat.le_refl _)
      have e : x k = y k := by
        simp at m
        subst k
        simpa [sum] using t.trans eq.symm
      rw [e]
      exact h j (.head _) k m
    | cons k ks =>
      apply (finite_test _ _ _ _ d).mpr
      intro js len
      apply small
      simp only [List.length_cons] at *
      omega

open Consistency Composition ParagraphSources

theorem registry [DecidableEq I] (d : distinct ids) (apps : Applications J H R (I → Nat))
    (domain : Assessment H R → Prop) (possible : Assessment H R → (I → Nat) → Prop)
    (a : Assessment H R) (legal : AllocationRegistry.Valid ids total base possible a)
    (covered : ∀ j x, possible a x → (Fits ids (row j) x ↔
      ((apps.part j).applies a →
        Witness (apps.part j).localModel ((apps.part j).inputs a) ((apps.part j).outcome x)))) :
    (∃ x, Witness (Family.model apps.atParagraph domain possible) a x) ↔
      ∀ js, js.length ≤ ids.length → Compatible ids total base row js := by
  rw [← sharp_test ids total base row d]
  apply exists_congr
  intro x
  rw [apps.witness_iff,Family.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨((legal x).mp ok).1,((legal x).mp ok).2,fun j => (covered j x ok).mpr (all j)⟩
  · rintro ⟨b,t,all⟩
    have ok := (legal x).mpr ⟨b,t⟩
    exact ⟨ok,fun j => (covered j x ok).mp (all j)⟩

section Tight
variable [DecidableEq I]

def unitBox : Bounds I := ⟨fun _ => 0,fun _ => 1⟩
def require (i : I) : Bounds I := ⟨fun k => if i = k then 1 else 0,fun _ => 1⟩

private theorem units (xs : List I) : sum (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sum,ih,Nat.add_comm]

private theorem single (xs : List I) (d : distinct xs) (i : I) :
    sum (require i).low xs = if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [sum]
  | cons k ks ih =>
    rw [sum,ih d.2]
    by_cases h : i = k
    · subst k
      simp [require,d.1]
    · simp [require,List.mem_cons,h]

private theorem missing (d : distinct ids) (js : List I) (short : js.length < ids.length) :
    ∃ i ∈ ids, i ∉ js := by
  let hit := fun (xs : List I) (i : I) => if i ∈ xs then 1 else 0
  have count (xs : List I) : sum (hit xs) ids ≤ xs.length := by
    induction xs with
    | nil =>
      have zero : ∀ ys : List I, sum (hit []) ys = 0 := by
        intro ys
        induction ys <;> simp_all only [sum,hit,List.not_mem_nil,if_false,Nat.add_zero]
      rw [zero]; exact Nat.zero_le _
    | cons i xs ih =>
      have le := sum_le ids (hit (i :: xs)) (fun k => (require i).low k + hit xs k) (by
        intro k _
        by_cases eq : i = k
        · subst k
          simp [require,hit]; omega
        · simp [require,hit,List.mem_cons,Ne.symm eq,eq])
      rw [ReturnCapacity.add ids (require i).low (hit xs),single ids d i] at le
      simp only [List.length_cons]
      split at le <;> omega
  by_cases h : ∃ i ∈ ids, i ∉ js
  · exact h
  have eq := sum_eq ids (hit js) (fun _ => 1) (by
    intro i m
    by_cases yes : i ∈ js
    · simp [hit,yes]
    exact False.elim (h ⟨i,m,yes⟩))
  have b := count js
  rw [eq,units] at b
  omega

/-- N требований по единице при остатке N−1. Каждый более короткий
список выполним, вместе требования противоречат общему остатку. -/
theorem tight (d : distinct ids) (pos : 0 < ids.length) :
    (∀ js : List I, js.length < ids.length →
      Compatible ids (ids.length-1) unitBox require js) ∧
    ¬Compatible ids (ids.length-1) unitBox require ids := by
  constructor
  · intro js short
    obtain ⟨i,m,absent⟩ := missing ids d js short
    let x := fun k => 1 - (require i).low k
    refine ⟨x,fun k _ => ⟨Nat.zero_le _,Nat.sub_le ..⟩,?_,?_⟩
    · have eq := sub ids (fun _ => 1) (require i).low (by
        intro k _
        simp [require]
        split <;> decide)
      rw [single ids d i,if_pos m,units] at eq
      change sum x ids + 1 = ids.length at eq
      omega
    · intro j n k _
      refine ⟨?_,Nat.sub_le ..⟩
      by_cases eq : j = k
      · subst k
        have ne : i ≠ j := fun e => absent (e.symm ▸ n)
        simp [x,require,ne]
      · simp [require,eq]
  · rintro ⟨x,_,eq,h⟩
    have le := sum_le ids (fun _ => 1) x (by
      intro i m
      simpa [require] using (h i m i m).1)
    rw [units,eq] at le
    omega
end Tight

end Obligations.Audit.AllocationConflict
