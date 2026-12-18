import Audit.SubjectB.Dockets

/-!
Полная справка, отдельный вопрос и проверка достоверности представленного
документа имеют разные области. Никаких ответов и флагов прежнего сравнения
во входе этих проверок нет. Сетка фиксирует язык опыта, а не предел права.
-/
namespace B5
open Obligations.Audit.Trial272

abbrev Vector := List Nat
abbrev Frame := List Vector

def coords (allow : Frame) (v : Vector) : Bool :=
  match allow, v with
  | [], [] => true
  | xs::tail, a::as => xs.contains a && coords tail as
  | _, _ => false

inductive Region where
  | badKey | incomplete | overlong | untested | inside
  deriving DecidableEq, Repr
def region (allow : Frame) (v : Vector) : Region :=
  if v.length < 6 || v.length < allow.length then .incomplete
  else if v.length > allow.length then .overlong
  else if v.head? != some 1 then .badKey
  else if coords allow v then .inside else .untested

/-- Обе отметки являются границами одного события или последовательности.
0 в поле срока кодирует отсутствие фиксированного срока. -/
def conflicts (n : Nat) (fs : Vector) : List Nat :=
  match n, fs with
  | 182, [f,k,_] => if k < f then [15] else []
  | 225, [a,b,_] => if b < a then [11] else []
  | 243, [a,b,_] => if b < a then [12] else []
  | 259, [g,o,d] => (if o < g then [13] else []) ++
                     (if d != 0 && d < o then [14] else [])
  | _, _ => []

/-- Эти требования относятся к смыслу проводки и к единственному основанию
в данной схеме. Физический платёж или получение бумаги этим не опровергнуты. -/
def entries (n cut seen : Nat) (fs : Vector) : List Nat :=
  match n, fs with
  | 109, [docs,rights,secured] =>
    let paid := if cut < 2 then 0 else 3650
    (if paid < docs then [21] else []) ++
    (if (if secured = 1 then paid else 0) < rights then [22] else [])
  | 179, [_,harm,act,consent] =>
    if act = 1 && (harm = 0 || consent = 1) then [23] else []
  | 191, [cost,base,part,own] =>
    if own = 1 && 23 ≤ seen && cost - base < part then [24] else []
  | 201, [cap,other,pay] =>
    if cap < (if 4 ≤ cut then other else 0) + (if 6 ≤ cut then pay else 0) then [25] else []
  | _, _ => []

/-- Предупреждения. Запрос о допустимости, сама нехватка доказательств и
неправильный судебный акт остаются доступными для оценки. -/
def alerts (n cut seen : Nat) (fs : Vector) : List Nat :=
  match n, fs with
  | 78, [_,1,1] => [31]
  | 130, [_,tick] => if seen < cut || (seen = cut && tick < 2) then [32] else []
  | 139, [p,z,_] => if z < 30 || p-40 < z-30 then [33] else []
  | 140, [4,0,_] => [34]
  | 144, [paid,5] => if cut = 41 && paid > 0 then [35] else []
  | 148, [1,3] => [36]
  | 169, [_,a,b] => if b = 0 || b < a then [37] else []
  | 191, [cost,base,part,own] =>
    if cost-base < part && (own != 1 || seen < 23) then [39] else []
  | 201, [cap,other,pay] => if cut < 6 && cap < other + pay then [40] else []
  | 209, _ => if seen < cut then [41] else []
  | 247, [asked,intent,act] =>
    if act = 0 || seen < 20 then [] else if asked = 0 then [42]
    else if intent = 0 && act < 80000 then [43] else []
  | 251, [a,b,d] => if b < a || b > 120000 || (d = 0 && (a > 0 || b < 120000)) then [44] else []
  | 269, [0,2,1] => if 15 ≤ cut then [45] else []
  | _, _ => []

structure Intake where
  wire : Region
  impossible : List Nat := []
  incompatible : List Nat := []
  notes : List Nat := []
  deriving Repr, DecidableEq

def intake (n : Nat) (allow : Frame) (v : Vector) : Intake :=
  let t := region allow v
  match t, v with
  | .inside, _::cut::_::seen::_::_::fs =>
    ⟨t,conflicts n fs,entries n cut seen fs,alerts n cut seen fs⟩
  | _, _ => {wire := t}

/-- Два фильтра и полный диагностический журнал, с которым можно
проверять узкие вопросы и сохранять остановки на отброшенных входах. -/
def Intake.historical (x : Intake) : Bool := x.wire == .inside && x.impossible.isEmpty
def Intake.admitted (x : Intake) : Bool := x.historical && x.incompatible.isEmpty
def Region.number : Region → Nat
  | .badKey => 0 | .incomplete => 1 | .overlong => 2 | .untested => 3 | .inside => 4

def Intake.toRows (x : Intake) : Outcomes :=
  [[x.wire.number, bit x.historical, bit x.admitted], x.impossible, x.incompatible, x.notes]

theorem preserve_unknowns (t : Region) (a b m k : List Nat) :
    (Intake.mk t a b m).admitted = (Intake.mk t a b k).admitted := rfl

theorem window_realizable (a b : Nat) : (∃ t, a ≤ t ∧ t ≤ b) ↔ a ≤ b := by
  constructor
  · rintro ⟨t,h,k⟩; exact Nat.le_trans h k
  · intro h; exact ⟨a,Nat.le_refl _,h⟩

/-- Профиль подтверждения совершённого обозначения.
Для расписания будущего выбора понадобилось бы иное поле. -/
theorem valid182 (f k id : Nat) :
    conflicts 182 [f,k,id] = [] ↔ ∃ t, f ≤ t ∧ t ≤ k := by
  rw [window_realizable]; simp [conflicts,Nat.not_lt]

theorem valid225 (a b i : Nat) :
    conflicts 225 [a,b,i] = [] ↔ ∃ t, a ≤ t ∧ t ≤ b := by
  rw [window_realizable]; simp [conflicts,Nat.not_lt]

theorem valid243 (a b i : Nat) :
    conflicts 243 [a,b,i] = [] ↔ ∃ t, a ≤ t ∧ t ≤ b := by
  rw [window_realizable]; simp [conflicts,Nat.not_lt]

theorem valid259 (g o d : Nat) :
    conflicts 259 [g,o,d] = [] ↔ g ≤ o ∧ (d = 0 ∨ o ≤ d) := by
  simp [conflicts, Nat.not_lt, List.append_eq_nil]
  omega

theorem fits109 (cut d r s k : Nat) :
    entries 109 cut k [d,r,s] = [] ↔
    d ≤ (if cut < 2 then 0 else 3650) ∧
    r ≤ (if s = 1 then (if cut < 2 then 0 else 3650) else 0) := by
  simp [entries,List.append_eq_nil,Nat.not_lt]

theorem fits191 (cut cost base part : Nat) (k : Nat) (visible : 23 ≤ k) :
    entries 191 cut k [cost,base,part,1] = [] ↔
    ∃ remainder, part + remainder = cost - base := by
  simp [entries,visible,Nat.not_lt]
  constructor
  · intro h
    exact ⟨_ , Nat.add_sub_of_le h⟩
  · rintro ⟨r,h⟩; omega

theorem fits201 (cap other paid k : Nat) :
    entries 201 6 k [cap,other,paid] = [] ↔
    ∃ rest, other + paid + rest = cap := by
  simp [entries,Nat.not_lt]
  constructor
  · intro h
    exact ⟨_ , Nat.add_sub_of_le h⟩
  · rintro ⟨r,h⟩; omega
end B5
