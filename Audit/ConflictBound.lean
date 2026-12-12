import Audit.LocalVariants

namespace Obligations.Audit.ConflictBound
open Consistency ParagraphFields LocalVariants

variable {H R K I : Type} {V : K → Type}
variable (uses : I → Use H R K V) (a : Assessment H R)

def fits (xs : List I) := ∃ o, ∀ i ∈ xs, accepts (uses i) a o

/-- Все записи, которые могут понадобиться для перечисленных применений
четырёх параграфов гл. 3. Список может содержать лишние варианты. -/
def rows (xs : List I) : List (Report K V) :=
  xs.bind fun i => (candidates (uses i).number (uses i).args ((uses i).inputs a)).map (uses i).encode

def bound (xs : List I) := max 2 (xs.length + (rows uses a xs).length)

/-- Даже при нескольких возможных исходах проекция на общие поля
может быть единственной в конкретном деле. -/
def rigid (i : I) := (uses i).applies a →
    let u := uses i
    let m := (Paragraphs.instanceAt u.number u.args).model
    ∀ x y, Composition.Witness m (u.inputs a) x → Composition.Witness m (u.inputs a) y →
      u.encode x = u.encode y

theorem fixed_rigid (ok : ∀ i, validUse (uses i) a) (i : I)
    (h : fixed (uses i).number = true) : rigid uses a i := by
  intro active u m x y w q
  obtain ⟨valid,eq⟩ := ok i active
  exact eq x y w q (fixed_same _ h _ _ _ _ valid w q)

private def excludes (r : Report K V) (i : I) :=
  rigid uses a i ∧
  ∀ o, accepts (uses i) a o → extendsReport o r → False

private theorem select (rs : List (Report K V)) :
    ∃ ys : List I, ys.length ≤ rs.length ∧
      (∀ j ∈ ys, rigid uses a j) ∧
      ∀ r ∈ rs, (∃ i, excludes uses a r i) → ∃ j ∈ ys, excludes uses a r j := by
  induction rs with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨ys,len,fix,hit⟩ := ih
    by_cases h : ∃ i, excludes uses a r i
    · obtain ⟨i,bad⟩ := h
      refine ⟨i :: ys,Nat.succ_le_succ len,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | m
        · exact bad.1
        · exact fix _ m
      · intro q hq e
        rcases List.mem_cons.mp hq with rfl | m
        · exact ⟨_,.head _,bad⟩
        · obtain ⟨j,hj,b⟩ := hit q m e
          exact ⟨j,.tail _ hj,b⟩
    · refine ⟨ys,Nat.le.step len,fix,?_⟩
      intro q hq e
      rcases List.mem_cons.mp hq with rfl | m
      · exact False.elim (h e)
      · exact hit q m e

private def forced (k : K) (v : V k) :=
  ∃ i, rigid uses a i ∧ ∀ o, accepts (uses i) a o → o k = v

/-- Восстанавливаем исход, меняя лишь поля, заданные
однозначными применениями. -/
private theorem fill (base : Outcome K V)
    (pairs : ∀ i j, rigid uses a i → rigid uses a j →
      ∃ o, accepts (uses i) a o ∧ accepts (uses j) a o) :
    ∃ o, (∀ k v, forced uses a k v → o k = v) ∧
      ∀ r, extendsReport base r → (¬ ∃ j, excludes uses a r j) → extendsReport o r := by
  have field (k : K) : ∃ z : V k, (∀ v, forced uses a k v → z = v) ∧
      ∀ r, extendsReport base r → (¬ ∃ j, excludes uses a r j) →
        ∀ v, r k = some v → z = v := by
    by_cases h : ∃ v, forced uses a k v
    · obtain ⟨v,i,fi,hi⟩ := h
      refine ⟨v,?_,?_⟩
      · rintro w ⟨j,fj,hj⟩
        obtain ⟨o,l,r⟩ := pairs i j fi fj
        exact (hi o l).symm.trans (hj o r)
      · intro r _ ok w hw
        apply Classical.byContradiction
        intro ne
        exact ok ⟨i,fi,fun o acc ext => ne ((hi o acc).symm.trans (ext k w hw))⟩
    · exact ⟨base k,fun v hv => False.elim (h ⟨v,hv⟩),fun _ ext _ => ext k⟩
  exact ⟨fun k => (field k).choose,fun k => (field k).choose_spec.1,
    fun r ext good k => (field k).choose_spec.2 r ext good⟩

def pairsAgree := ∀ i j, rigid uses a i → rigid uses a j →
  ∃ o, accepts (uses i) a o ∧ accepts (uses j) a o

def covers (xs : List I) := ∀ i, (uses i).applies a → ¬ rigid uses a i → i ∈ xs

private theorem append_mem (x : I) (l r : List I) : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l <;> simp_all only [List.nil_append,List.cons_append,List.mem_cons,List.not_mem_nil,false_or,or_assoc]

/-- Нужны все пары однозначных применений и один конечный набор.
Список xs должен включать каждое активное применение с вариантами. -/
theorem compress (ok : ∀ i, validUse (uses i) a) (xs : List I) (all : covers uses a xs) :
    ∃ ys : List I, ys.length ≤ (rows uses a xs).length ∧
      (∀ j ∈ ys, rigid uses a j) ∧
      ((∃ o, ∀ i, accepts (uses i) a o) ↔ pairsAgree uses a ∧ fits uses a (xs ++ ys)) := by
  obtain ⟨ys,len,fix,hit⟩ := select uses a (rows uses a xs)
  refine ⟨ys,len,fix,?_⟩
  constructor
  · rintro ⟨o,w⟩
    exact ⟨fun i j _ _ => ⟨o,w i,w j⟩,o,fun i _ => w i⟩
  rintro ⟨pairs,base,good⟩
  obtain ⟨o,set,keep⟩ := fill uses a base pairs
  refine ⟨o,?_⟩
  intro i active
  by_cases h : rigid uses a i
  · obtain ⟨_,acc,_⟩ := pairs i i h h
    obtain ⟨x,w,_⟩ := acc active
    refine ⟨x,w,?_⟩
    intro k v hv
    apply set
    refine ⟨i,h,?_⟩
    intro out accept
    obtain ⟨y,q,ext⟩ := accept active
    rw [h active x y w q] at hv
    exact ext k v hv
  · have m := all i active h
    obtain ⟨x,w,ext⟩ := good i ((append_mem ..).mpr (.inl m)) active
    refine ⟨x,w,keep _ ext ?_⟩
    have mem : (uses i).encode x ∈ rows uses a xs :=
      (Composition.member_bind ..).mpr ⟨i,m,List.mem_map.mpr ⟨x,variable_cases _ (fun e => h (fixed_rigid uses a ok i e)) _ _ x w,rfl⟩⟩
    intro conflict
    obtain ⟨j,hj,_,bad⟩ := hit _ mem conflict
    exact bad base (good j ((append_mem ..).mpr (.inr hj))) ext

theorem bounded_iff (ok : ∀ i, validUse (uses i) a) (xs : List I) (all : covers uses a xs) :
    (∃ o, ∀ i, accepts (uses i) a o) ↔
      ∀ zs : List I, zs.length ≤ bound uses a xs → fits uses a zs := by
  constructor
  · rintro ⟨o,w⟩ zs _
    exact ⟨o,fun i _ => w i⟩
  intro check
  obtain ⟨ys,len,_,eq⟩ := compress uses a ok xs all
  apply eq.mpr
  constructor
  · intro i j _ _
    obtain ⟨o,w⟩ := check [i,j] (Nat.le_max_left _ _)
    exact ⟨o,w i (.head _),w j (.tail _ (.head _))⟩
  · apply check
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left len _) (Nat.le_max_right _ _)

theorem conflict (ok : ∀ i, validUse (uses i) a) (xs : List I) (all : covers uses a xs)
    (bad : ¬ ∃ o, ∀ i, accepts (uses i) a o) :
    ∃ zs : List I, zs.length ≤ bound uses a xs ∧ ¬ fits uses a zs := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply (bounded_iff uses a ok xs all).mpr
  intro zs len
  exact Classical.byContradiction (fun h => no ⟨zs,len,h⟩)

end Obligations.Audit.ConflictBound
