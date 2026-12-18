import Facts

namespace Whole
set_option autoImplicit false

inductive State where
  | determined | uncertain | inapplicable
  | absent | missing | extra | both | noBranch
  | badOrder | pending | precision | unsupported | overpaid
  deriving Repr, DecidableEq

def State.code : State → Nat
  | .determined => 0 | .uncertain => 1 | .inapplicable => 2
  | .absent => 3 | .missing => 4 | .extra => 5 | .both => 6 | .noBranch => 7
  | .badOrder => 8 | .pending => 9 | .precision => 10 | .unsupported => 11
  | .overpaid => 12

def Gap.state : Gap → State
  | .badOrder => .badOrder | .pending => .pending | .precision => .precision
  | .unsupported => .unsupported | .overpaid => .overpaid

def accepts (p : Prepared) (s : Sheet) : Bool :=
  match p with
  | .error _ => false
  | .ok a => valid a s

def answer (p : Prepared) (s : Sheet) : Option Nat :=
  match p with
  | .error _ => none
  | .ok a => if valid a s then common a.see s else none

def classify (p : Prepared) (s : Sheet) : State :=
  match p with
  | .error e => e.state
  | .ok a =>
    if a.branches.isEmpty then .noBranch
    else if s.isEmpty then .absent
    else if !backed a s then (if covers a s then .extra else .both)
    else if !covers a s then .missing
    else if (common a.see s).isSome then .determined
    else if s.all (fun r => (a.see r).isNone) then .inapplicable
    else .uncertain

def bit (x : Bool) : Nat := if x then 1 else 0

def repeats : Sheet → Bool
  | [] => false
  | r::rs => rs.contains r || repeats rs

/-- Код состояния, приём, наличие строк и дубли. Затем ответ, список
версий, пропущенные версии, индексы чужих строк и матрица оснований. -/
def trace (p : Prepared) (s : Sheet) : Sheet :=
  let head := [(classify p s).code,bit (accepts p s),bit (!s.isEmpty),bit (repeats s)]
  let value := match answer p s with | some x => [x] | none => []
  match p with
  | .error _ => [head,value,[],[],[]]
  | .ok a =>
    let missed := a.branches.filter fun b => !(s.any (a.fits b))
    let foreign := (List.range s.length).filter fun j =>
      !(a.branches.any fun b => a.fits b (s.getD j []))
    [head,value,a.branches.map bit,missed.map bit,foreign] ++
      s.map fun r => a.branches.map fun b => bit (a.fits b r)

theorem empty (p : Prepared) : accepts p [] = false := by
  cases p with
  | error => rfl
  | ok a =>
    change valid a [] = false
    cases h : valid a [] with
    | false => rfl
    | true => exact False.elim (nonempty h rfl)

theorem rejected (p : Prepared) (s : Sheet) (h : accepts p s = false) :
    answer p s = none := by
  cases p with
  | error => rfl
  | ok a => simp only [accepts] at h; simp [answer,h]

theorem answer_iff (a : Rule) (s : Sheet) (v : Nat) (one : Functional a) :
    answer (.ok a) s = some v ↔ valid a s = true ∧
      ∀ b ∈ a.branches, ∀ r, a.fits b r = true → a.see r = some v := by
  cases h : valid a s with
  | false => simp [answer,h]
  | true => simp [answer,h,known_iff h one]

theorem status_iff (p : Prepared) (s : Sheet) :
    accepts p s = true ↔
      classify p s = .determined ∨ classify p s = .uncertain ∨ classify p s = .inapplicable := by
  cases p with
  | error e => cases e <;> simp [accepts,classify,Gap.state]
  | ok a =>
    cases es : s.isEmpty
    · cases en : a.branches.isEmpty <;> cases b : backed a s <;> cases c : covers a s <;>
        simp [accepts,valid,classify,es,en,b,c]
      cases common a.see s <;> simp
      split
      · rename_i h
        exact Or.inr (Or.inr h)
      · rename_i h
        exact Or.inr (Or.inl (by simpa using h))
    · have eq : s = [] := by cases s <;> simp_all [List.isEmpty]
      rw [eq,empty]
      cases h : a.branches.isEmpty <;> simp [classify,h,show ([] : Sheet).isEmpty = true from rfl]

end Whole
