import Audit.NoticeCopies

namespace Obligations.Audit.EvidenceConflict
open EvidenceCopies

variable {D A V : Type} [DecidableEq D] [DecidableEq A] [DecidableEq V]

def compatible (x y : Entry D A V) :=
  decide (x.key = y.key → x.body = y.body ∧
    (x.value = none ∨ y.value = none ∨ x.value = y.value))

def conflict (xs : Rows D A V) :=
  (xs.bind fun x => (xs.filter fun y => !compatible x y).map (fun y => (x,y))).head?

private theorem first {B : Type} (ls : List B) (p : B) (h : ls.head? = some p) : p ∈ ls := by
  cases ls with
  | nil => contradiction
  | cons x xs =>
    cases Option.some.inj h
    exact .head _

private theorem listed {B C : Type} (xs : List B) (f : B → List C) (y : C) :
    y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp [List.bind]
  | cons x xs ih =>
    change y ∈ f x ++ xs.bind f ↔ _
    rw [ChoiceLossBook.mem_append,ih]
    simp

def Disagree (x y : Entry D A V) :=
  x.key = y.key ∧ (x.body ≠ y.body ∨
    (x.value ≠ none ∧ y.value ≠ none ∧ x.value ≠ y.value))

theorem reported (xs : Rows D A V) (x y : Entry D A V)
    (h : conflict xs = some (x,y)) : x ∈ xs ∧ y ∈ xs ∧ Disagree x y := by
  unfold conflict at h
  obtain ⟨a,ha,mem⟩ := (listed ..).mp (first _ _ h)
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨m,n⟩ := List.mem_filter.mp hb
  refine ⟨ha,m,?_⟩
  by_cases k : x.key = y.key
  · refine ⟨k,?_⟩
    by_cases body : x.body = y.body
    · right
      simpa [compatible,k,body] using n
    exact .inl body
  · simp [compatible,k] at n

theorem clear (xs : Rows D A V) : conflict xs = none ↔ Coherent xs := by
  constructor
  · intro h x hx y hy k
    by_cases ok : compatible x y = true
    · exact (of_decide_eq_true ok) k
    have mem : (x,y) ∈ (xs.bind fun a =>
        (xs.filter fun b => !compatible a b).map (fun b => (a,b))) :=
      (listed ..).mpr ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,by simp [ok]⟩,rfl⟩⟩
    unfold conflict at h
    generalize xs.bind _ = ls at mem h
    cases ls <;> contradiction
  · intro ok
    cases e : conflict xs with
    | none => rfl
    | some p =>
      obtain ⟨x,y⟩ := p
      obtain ⟨hx,hy,k,bad⟩ := reported xs x y e
      obtain ⟨body,val⟩ := ok x hx y hy k
      rcases bad with bad|⟨u,v,w⟩
      · contradiction
      rcases val with e|e|e <;> contradiction

open NoticeCopies
variable {K P : Type} [DecidableEq K] [DecidableEq P]
def disputed (copies : List (Copy D K P)) := conflict (copies.map encode)

theorem notice_rejected (copies : List (Copy D K P)) :
    prepare copies = none ↔
      ∃ x ∈ copies, ∃ y ∈ copies, disputed copies = some (encode x,encode y) ∧
        x.1 = y.1 ∧ Disagree (encode x) (encode y) := by
  rw [NoticeCopies.rejected,← consistent_iff,← clear]
  constructor
  · intro no
    cases e : conflict (copies.map encode) with
    | none => contradiction
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨ha,hb,d⟩ := reported _ _ _ e
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact ⟨x,hx,y,hy,e,d.1,d⟩
  · rintro ⟨x,_,y,_,e,_⟩ h
    unfold disputed at e
    rw [h] at e
    contradiction

end Obligations.Audit.EvidenceConflict
