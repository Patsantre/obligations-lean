import Audit.FiniteCharacter

namespace Obligations.Audit.BinaryReports
open ParagraphFields

abbrev Node (I : Type) := I × Bool
def opposite (p : Node I) : Node I := (p.1,!p.2)

@[simp] theorem twice (p : Node I) : opposite (opposite p) = p := by simp [opposite]

variable {I K : Type} {V : K → Type} (rows : Node I → Report K V)

/-- Если выбор p исключает противоположность q, то p вынуждает q.
Каждое ребро указывает поле и два несовместимых значения. -/
inductive Path : Node I → Node I → Prop
  | edge {p q} (k : K) (x y : V k) : rows p k = some x →
      rows (opposite q) k = some y → x ≠ y → Path p q
  | trans {p q r} : Path p q → Path q r → Path p r

def Cycle := ∃ p, Path rows p (opposite p) ∧ Path rows (opposite p) p

theorem reverse {p q} (path : Path rows p q) : Path rows (opposite q) (opposite p) := by
  induction path with
  | edge k x y l r diff => exact .edge k y x r (by simpa using l) (Ne.symm diff)
  | trans _ _ left right => exact .trans right left

def satisfied (i : I) (o : Outcome K V) := ∃ b, extendsReport o (rows (i,b))

theorem forced (o : Outcome K V) (all : ∀ i, satisfied rows i o)
    {p q} (path : Path rows p q) (w : extendsReport o (rows p)) :
    extendsReport o (rows q) := by
  induction path with
  | @edge p q k x y l r diff =>
    obtain ⟨b,h⟩ := all q.1
    have eq : (q.1,b) = q ∨ (q.1,b) = opposite q := by
      cases q with | mk i t => cases t <;> cases b <;> simp [opposite]
    rcases eq with eq | eq
    · exact eq ▸ h
    · rw [eq] at h
      exact False.elim (diff ((w k x l).symm.trans (h k y r)))
  | trans _ _ first last => exact last (first w)

private theorem cannot {p q} (o : Outcome K V) (all : ∀ i, satisfied rows i o)
    (path : Path rows p q) (left : extendsReport o (rows p))
    (right : extendsReport o (rows (opposite q))) : False := by
  induction path with
  | edge k x y l r diff => exact diff ((left k x l).symm.trans (right k y r))
  | trans path _ _ ih => exact ih (forced rows o all path left) right

theorem sound (o : Outcome K V) (all : ∀ i, satisfied rows i o) : ¬ Cycle rows := by
  rintro ⟨⟨i,b⟩,l,r⟩
  obtain ⟨t,h⟩ := all i
  by_cases eq : b = t
  · subst t
    exact cannot rows o all l h (by simpa using h)
  · have e : (i,t) = opposite (i,b) := by cases b <;> cases t <;> simp_all [opposite]
    rw [e] at h
    exact cannot rows o all r h h

def Safe (chosen : Node I → Prop) :=
  ∀ p, chosen p → ∀ q, chosen q → ¬ Path rows p (opposite q)

private theorem symmetric {p q} (h : Path rows p (opposite q)) :
    Path rows q (opposite p) := by simpa using reverse rows h

theorem safe_extend (chosen : Node I → Prop) (ok : Safe rows chosen) (p : Node I) :
    Safe rows (fun t => t = p ∨ chosen t) ↔
      ¬ Path rows p (opposite p) ∧ ∀ t, chosen t → ¬ Path rows p (opposite t) := by
  constructor
  · intro h
    exact ⟨h p (Or.inl rfl) p (Or.inl rfl),fun t ht => h p (Or.inl rfl) t (Or.inr ht)⟩
  · rintro ⟨self,old⟩ x (rfl | l) y (rfl | r) path
    · exact self path
    · exact old _ r path
    · exact old _ l (symmetric rows path)
    · exact ok _ l _ r path

theorem safe_add (no : ¬ Cycle rows) (chosen : Node I → Prop) (ok : Safe rows chosen) (p : Node I) :
    Safe rows (fun t => t = p ∨ chosen t) ∨ Safe rows (fun t => t = opposite p ∨ chosen t) := by
  rw [safe_extend rows chosen ok,safe_extend rows chosen ok,twice]
  by_cases clash : ∃ t, chosen t ∧ Path rows p (opposite t)
  · obtain ⟨t,ht,h⟩ := clash
    have back := symmetric rows h
    right
    exact ⟨fun path => ok _ ht _ ht (.trans back (.trans path h)),
      fun u hu path => ok _ ht _ hu (.trans back path)⟩
  · have old := fun t ht h => clash ⟨t,ht,h⟩
    by_cases self : Path rows p (opposite p)
    · right
      refine ⟨fun path => no ⟨p,self,path⟩,?_⟩
      intro u hu path
      have back := symmetric rows path
      rw [twice] at back
      exact ok _ hu _ hu (.trans back (.trans self path))
    · exact .inl ⟨self,old⟩

private theorem finite (no : ¬ Cycle rows) (ids : List I) :
    ∃ chosen, Safe rows chosen ∧ ∀ i ∈ ids, ∃ b, chosen (i,b) := by
  induction ids with
  | nil => exact ⟨fun _ => False,fun _ h => False.elim h,by simp⟩
  | cons i ids ih =>
    obtain ⟨chosen,h,all⟩ := ih
    have next (b : Bool) : ∀ j ∈ i :: ids, ∃ c, (j,c) = (i,b) ∨ chosen (j,c) := by
      intro j m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨b,Or.inl rfl⟩
      · obtain ⟨c,hc⟩ := all j m
        exact ⟨c,Or.inr hc⟩
    rcases safe_add rows no chosen h (i,false) with good | good
    · exact ⟨_,good,next false⟩
    · exact ⟨_,good,next true⟩

private theorem realize (fallback : Outcome K V) (chosen : Node I → Prop) (h : Safe rows chosen) :
    ∃ o, ∀ p, chosen p → extendsReport o (rows p) := by
  have field (k) : ∃ v : V k, ∀ p, chosen p → ∀ x, rows p k = some x → v = x := by
    by_cases set : ∃ p, chosen p ∧ ∃ x, rows p k = some x
    · obtain ⟨p,hp,x,hx⟩ := set
      refine ⟨x,?_⟩
      intro q hq y hy
      exact Classical.byContradiction fun diff =>
        h p hp q hq (.edge k x y hx (by simpa using hy) diff)
    · exact ⟨fallback k,fun p hp x hx => False.elim (set ⟨p,hp,x,hx⟩)⟩
  exact ⟨fun k => (field k).choose,fun p hp k => (field k).choose_spec p hp⟩

theorem exact_criterion (fallback : Outcome K V) :
    (∃ o, ∀ i, satisfied rows i o) ↔ ¬ Cycle rows := by
  refine ⟨fun ⟨o,all⟩ => sound rows o all,?_⟩
  intro no
  have checks (i : I) : FiniteCharacter.Tests (satisfied rows i) := by
    apply FiniteCharacter.single _ [rows (i,false),rows (i,true)]
    intro o
    simp [satisfied]
    constructor
    · rintro ⟨b,h⟩; cases b; exact .inl h; exact .inr h
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
  apply (FiniteCharacter.compact _ checks).mpr
  intro ids
  obtain ⟨chosen,h,all⟩ := finite rows no ids
  obtain ⟨o,w⟩ := realize rows fallback chosen h
  refine ⟨o,?_⟩
  intro i m
  obtain ⟨b,hb⟩ := all i m
  exact ⟨b,w _ hb⟩

end Obligations.Audit.BinaryReports
