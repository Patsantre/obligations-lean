import Exchanges
import Completion

/-! Ветви с явными исходными сведениями. Отдельный дополнительный
формат. Номером испытания или номером донора версия не определяется.
Порядок и повтор блоков несущественны. Внутри каждого блока требуются
все разрешённые строки по одной общей версии исходных фактов. -/
namespace Ledger.Detail
open Audit Narrow
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Каждый индекс относится только к хвосту сырых фактов. Время,
стороны вопроса и режим не извлекаются из предложения. -/
abbrev Alternatives := Nat → Nat → Row
def choices (decl : Alternatives) : Nat → Row → Sheet
  | _,[] => []
  | i,x::xs => decl i x :: choices decl (i+1) xs
def versions (decl : Alternatives) : Facts → List Facts
  | a::d::t::k::j::m::xs => (box (choices decl 0 xs)).map fun y => a::d::t::k::j::m::y
  | _ => []

structure Block where
  facts : Facts
  proposed : Sheet
abbrev Annex := List Block

def permitted (k : Guard) (v : Facts) (vs : List Facts) :=
  admissible (k v) && !vs.isEmpty && vs.all (fun x => admissible (k x))

def conforms (k : Guard) (vs : List Facts) (doc : Annex) :=
  doc.all (fun h => vs.contains h.facts && accepts (k h.facts) h.proposed) &&
  vs.all (fun v => doc.any (fun h => h.facts == v))

def verify (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex) :=
  permitted k v vs && conforms k vs doc

def resultOf (k : Guard) (h : Block) : Option Data :=
  match answer (k h.facts) h.proposed with
  | some (.value d) => some d
  | _ => none

def readBlocks (k : Guard) : Annex → Option Data
  | [] => none
  | h::hs =>
    let r := resultOf k h
    if hs.all (fun a => decide (resultOf k a = r)) then r else none

def issue (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex) :=
  if verify k v vs doc then readBlocks k doc else none

/-- Сравнение с буквальным объединением строк после раскрытия статусов.
Это другой вопрос. Поля, кодирующие сам пробел, могут измениться. -/
def fromCase (g : Gate) (r : Row) :=
  match g with | .ready m .. => branch m r | _ => false
def includes (g : Gate) (s : Sheet) :=
  match g with | .ready m .. => covers m s | _ => false
def literal (k : Guard) (v : Facts) (vs : List Facts) (s : Sheet) :=
  permitted k v vs && s.all (fun r => vs.any (fun x => fromCase (k x) r)) &&
  vs.all (fun x => includes (k x) s)

/-- Все разрешённые продолжения перечислены до чтения ведомости. -/
theorem fixed (decl : Alternatives) (a d t k j m : Nat) (xs z : Row) :
    z ∈ versions decl (a::d::t::k::j::m::xs) ↔
    ∃ y, grid (choices decl 0 xs) y = true ∧ z = a::d::t::k::j::m::y := by
  simp only [versions,List.mem_map,grid_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

def Proper (decl : Alternatives) := ∀ n x, decl n x ≠ []
theorem inhabited (decl : Alternatives) (ok : Proper decl) (n : Nat) (xs : Row) :
    box (choices decl n xs) ≠ [] := by
  induction xs generalizing n with
  | nil => simp [choices,box]
  | cons x xs ih =>
    have a := ok n x
    have b := ih (n+1)
    simp only [choices,box]
    cases h : decl n x with
    | nil => exact False.elim (a h)
    | cons y ys =>
      cases e : box (choices decl (n+1) xs) with
      | nil => exact False.elim (b e)
      | cons z zs => simp [spread]

theorem nonempty_versions (decl : Alternatives) (ok : Proper decl) (a d t k j m : Nat)
    (xs : Row) : versions decl (a::d::t::k::j::m::xs) ≠ [] := by
  simp only [versions]
  cases h : box (choices decl 0 xs) with
  | nil => exact False.elim (inhabited decl ok 0 xs h)
  | cons y ys => simp

def Scope (k : Guard) (v : Facts) (vs : List Facts) :=
  admissible (k v) = true ∧ vs ≠ [] ∧ ∀ x ∈ vs, admissible (k x) = true

def Legitimate (g : Gate) (s : Sheet) :=
  ∃ m q b, g = .ready m q b ∧ Exact m s

def AllBranches (k : Guard) (vs : List Facts) (doc : Annex) :=
  (∀ h ∈ doc, h.facts ∈ vs ∧ Legitimate (k h.facts) h.proposed) ∧
  (∀ x ∈ vs, ∃ h ∈ doc, h.facts = x)

theorem scope_iff (k : Guard) (v : Facts) (vs : List Facts) :
    permitted k v vs = true ↔ Scope k v vs := by
  cases vs <;> simp [Scope,permitted,List.all_eq_true,List.isEmpty,and_assoc]

theorem belongs (g : Gate) (s : Sheet) :
    accepts g s = true ↔ Legitimate g s := by
  cases g <;> simp [accepts,criterion,Legitimate]

theorem listed (v : Facts) (vs : List Facts) :
    vs.contains v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [List.contains,List.elem]
  | cons a xs ih =>
    simp only [List.mem_cons, List.contains,List.elem] at ih ⊢
    by_cases h : v = a
    · subst a
      simp
    · have no : (v == a) = false := by simp [h]
      simp [no,ih,h]

theorem all_iff (k : Guard) (vs : List Facts) (doc : Annex) :
    conforms k vs doc = true ↔ AllBranches k vs doc := by
  simp only [conforms,AllBranches,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    listed,belongs,beq_iff_eq]

theorem check_iff (k : Guard) (v : Facts) (vs : List Facts) (doc : Annex) :
    verify k v vs doc = true ↔ Scope k v vs ∧ AllBranches k vs doc := by
  simp only [verify,Bool.and_eq_true,scope_iff,all_iff]

end Ledger.Detail
