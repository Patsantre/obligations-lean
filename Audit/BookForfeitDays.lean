import Audit.BookAccessoryTests
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

abbrev Mask := Nat → Bool

def resolve (i : Incident K P) (m : Mask) : Incident K P :=
  { i with responsibleOn := fun d => match i.responsibleOn d with
    | .unknown => if m d then .liable else .excused
    | r => r }

def offsets (p : Period) (day : Nat) :=
  List.range (p.lastDay.elim day (min day) + 1 - p.firstDay)

def addDay (i : Incident K P) (p : Period) (allow : Bool) (a : Violations) (j : Nat) : Violations :=
  let d := p.firstDay + j
  match i.breachOn d with
  | none => a
  | some base =>
    match i.responsibleOn d with
    | .liable => ⟨true, a.baseSum + base⟩
    | .unknown => if allow then ⟨true, a.baseSum + base⟩ else a
    | .excused => a

def tally (i : Incident K P) (p : Period) (day : Nat) (m : Mask) :=
  (resolve i m).bases p day false

theorem onDays (i : Incident K P) (p : Period) (day : Nat) (m n : Mask)
    (u : Bool) (h : ∀ j ∈ offsets p day, m (p.firstDay+j) = n (p.firstDay+j)) :
    (resolve i m).bases p day u = tally i p day n := by
  change (offsets p day).foldl (addDay (resolve i m) p u) ⟨false,0⟩ =
    (offsets p day).foldl (addDay (resolve i n) p false) ⟨false,0⟩
  generalize offsets p day = l at *
  suffices ∀ a, l.foldl (addDay (resolve i m) p u) a =
      l.foldl (addDay (resolve i n) p false) a from this _
  induction l with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro a
    have eq : addDay (resolve i m) p u a j = addDay (resolve i n) p false a j := by
      simp only [addDay, resolve, h j (by simp)]
      cases i.responsibleOn (p.firstDay+j) <;> cases n (p.firstDay+j) <;> rfl
    simp only [List.foldl,eq]
    exact ih (fun k hk => h k (by simp [hk])) _

theorem endpoint (i : Incident K P) (p : Period) (day : Nat) (u : Bool) :
    tally i p day (fun _ => u) = i.bases p day u := by
  have eq : addDay (resolve i (fun _ => u)) p false = addDay i p u := by
    funext a j
    simp only [addDay,resolve]
    cases i.responsibleOn (p.firstDay+j) <;> cases u <;> rfl
  change (offsets p day).foldl (addDay (resolve i (fun _ => u)) p false) ⟨false,0⟩ =
    (offsets p day).foldl (addDay i p u) ⟨false,0⟩
  rw [eq]

end Obligations.Audit.BookForfeit
