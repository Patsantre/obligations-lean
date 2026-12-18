import B5Dispatch
import B5Evidence

namespace B5.Scope
open Obligations.Audit Obligations.Audit.Trial272 Obligations.Audit.SubjectB.Dockets

/-- Пустой вектор означает остановку. Все ответы испытаний ширины ≥ 2.
Пустой список продолжений тоже не даёт права на ответ. -/
def unanimous : List Vector → Vector
  | [] => []
  | x::xs => if xs.all (· == x) then x else []

theorem unanimous_iff (xs : List Vector) (a : Vector) (nonzero : a ≠ []) :
    unanimous xs = a ↔ (xs ≠ [] ∧ ∀ z ∈ xs, z = a) := by
  cases xs with
  | nil => simp [unanimous,Ne.symm nonzero]
  | cons x xs =>
    by_cases same : xs.all (· == x) = true
    · have h := List.all_eq_true.mp same
      simp [unanimous,same]
      intro eq
      subst a
      exact fun z u => eq_of_beq (h z u)
    simp [unanimous,same,Ne.symm nonzero]
    intro eq
    subst a
    apply Classical.byContradiction
    intro h
    exact same (List.all_eq_true.mpr fun i t => (beq_iff_eq _ _).mpr (Classical.byContradiction (fun ne => h ⟨i,t,ne⟩)))

/-- Нуль здесь только признак отсутствия значения. Наблюдение n
кодируется как n+1, в том числе нулевое наблюдение. -/
def common : List Nat → Nat
  | [] => 0
  | x::xs => if xs.all (· == x) then x else 0

theorem common_iff (xs : List Nat) (a : Nat) :
    common xs = a+1 ↔ xs ≠ [] ∧ ∀ z ∈ xs, z = a+1 := by
  cases xs with
  | nil => simp [common]
  | cons x xs =>
    by_cases same : xs.all (· == x) = true
    · have h := List.all_eq_true.mp same
      simp [common,same]
      intro eq z u
      exact (eq_of_beq (h z u)).trans eq
    simp [common,same]
    intro eq
    apply Classical.byContradiction
    intro h
    exact same (List.all_eq_true.mpr fun i t => (beq_iff_eq _ _).mpr
      (Classical.byContradiction (fun ne => h ⟨i,t,fun e => ne (e.trans eq.symm)⟩)))

def shared (w : Nat) (rows : List Vector) :=
  (List.range w).map fun i => common (rows.map (fun r => r.getD i 0))

abbrev Rule := Nat × List Nat × List Nat
def showAt (rules : List Rule) (notes r : Vector) (i : Nat) : Nat :=
  if notes.contains 31 || (notes.contains 42 && i != 0) ||
      (notes.contains 43 && (i == 1 || i == 2)) ||
      rules.any (fun rule => rule.2.1.contains (r.getD rule.1 0) && rule.2.2.contains i)
  then 0 else (r.getD i 0)+1

structure Observation where
  number : Nat
  fields : Vector
  listed : Bool
  historical : Bool
  admitted : Bool
  before : Vector
  after : Vector
  known : Vector
  deriving Repr, DecidableEq

abbrev Series := List (Vector × Outcomes × Outcomes)
def joins (vs : List Vector) (s t : List Outcomes) : Series :=
  List.zip vs (List.zip s t)

def measured (n : Nat) (p : Trial) (vs : List Vector) : Series :=
  joins vs (vs.map (inspect p)) (vs.map (rerun n p))

def summary (rules : List Rule) (id : Nat) (obs : Vector × Outcomes × Outcomes) :
    Option Observation :=
  match obs with
  | (fields, [w,_,listed,good]::(count::_)::_::oldRows,
      [4,h,m]::_::_::notes::[state,a,b]::f::g::newRows) =>
    let safe := a > 0 && b > 0 && (f ++ g).all (· == 3)
    let seen := if safe then newRows.map fun row => (List.range w).map (showAt rules notes row)
                else []
    some ⟨id,fields.drop 1,listed == 1,h == 1,m == 1,
      if good == 1 && count == 1 then oldRows.headD [] else [],
      if state == 10 || state == 11 then newRows.headD [] else [],shared w seen⟩
  | _ => none

def compileFrom (rules : List Rule) : Nat → Series → List Observation
  | _,[] => []
  | k,r::rs =>
    let more := compileFrom rules (k+1) rs
    match summary rules k r with
    | some a => a :: more
    | none => more

theorem stack (p : List Rule) (n : Nat) (xs ys : Series) :
    compileFrom p n (xs ++ ys) =
      compileFrom p n xs ++ compileFrom p (n + xs.length) ys := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    cases h : summary p n a <;>
      simp only [List.cons_append,compileFrom,h,ih,List.length_cons,
        Nat.add_assoc,Nat.add_comm 1,List.append_assoc] <;>
      simp [Nat.add_comm, Nat.add_left_comm] <;>
      rw [ih, Nat.add_assoc, Nat.add_comm 1]

theorem weave {p : List Rule} {n m : Nat} {xs ys : Series} {a b : List Observation}
    (l : compileFrom p n xs = a) (r : compileFrom p m ys = b) (sz : n + xs.length = m) :
    compileFrom p n (xs ++ ys) = a ++ b := by rw [stack,sz,l,r]

def covers : Vector → Vector → Bool
  | [],[] => true
  | j::js,t::ts => (j == 0 || j == t+1) && covers js ts
  | _,_ => false

def select (w : Nat) (items : List Observation) (q : Vector) : List Vector :=
  let xs := items.filter (fun h => covers q h.fields)
  let r := xs.filter (·.listed)
  let h := xs.filter (·.historical)
  let m := xs.filter (·.admitted)
  [r.map (·.number),xs.map (·.number),h.map (·.number),m.map (·.number),
   unanimous (r.map (·.before)),unanimous (xs.map (·.before)),
   unanimous (h.map (·.before)),unanimous (m.map (·.before)),
   unanimous (m.map (·.after)),shared w (m.map (·.known))]

theorem selectedScope (xs : List Observation) (q : Vector) (v : Observation) :
    v ∈ (xs.filter (fun h => covers q h.fields)).filter (·.admitted) ↔
       v ∈ xs ∧ covers q v.fields = true ∧ v.admitted = true := by
  simp [List.mem_filter,and_assoc]

def study (rules : List Rule) (w : Nat) (data : Series) (queries : List Vector) :=
  let obs := compileFrom rules 0 data
  queries.map (select w obs)

end B5.Scope
