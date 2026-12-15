import Audit.BookAutonomyPermission
namespace Obligations.Audit.BookAutonomy
open IndependentGuarantee IndependentGuarantee.Independence
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Line (g : Terms K P) where
  z : Offset K P
  origin : z.active.originalCreditor = g.principal
  assigned : z.active.assignment.isNone = false

variable {g : Terms K P}

def key (l : Line g) := l.z.active.id
def day (l : Line g) := l.z.declaration.madeOn
def direct (l : Line g) := g.assignedSetoff.permits (key l)

def passes (a : Option (Permission K P)) (l : Line g) :=
  (({l.z with agreement := a} : Offset K P).permissionFrom g 0 (day l)).isSome = true

theorem passes_iff (a : Option (Permission K P)) (l : Line g) :
    passes a l ↔ direct l = true ∨
      ∃ p, a = some p ∧ aligned g p = true ∧
        p.scope.permits (key l) = true ∧ p.effectiveOn ≤ day l :=
  permission _ g 0 (day l) l.origin l.assigned

def required (yes : List (Line g)) := (yes.filter (fun l => !direct l)).map key

theorem required_iff (yes : List (Line g)) (k : K) :
    k ∈ required yes ↔ ∃ l ∈ yes, direct l = false ∧ key l = k := by
  simp [required,List.mem_filter,and_assoc]

def after (ks : List K) : List (Line g) → Nat
  | [] => 0
  | n :: ns => if key n ∈ ks then max (day n + 1) (after ks ns) else after ks ns

theorem after_iff (ks : List K) (no : List (Line g)) (t : Nat) :
    after ks no ≤ t ↔ ∀ n ∈ no, key n ∈ ks → day n < t := by
  induction no with
  | nil => simp [after]
  | cons n ns ih =>
    by_cases h : key n ∈ ks <;> simp [after,h,Nat.max_le,ih]
    intro _; rfl

end Obligations.Audit.BookAutonomy
