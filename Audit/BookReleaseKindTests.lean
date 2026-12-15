import Audit.BookReleaseKindScan
namespace Obligations.Audit.BookReleaseKind
open Damages.PerformanceAfterLiability
open Surety (Moment)
variable {K P A : Type}

open Lean in
elab "kindImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.PerformanceAfterLiability 0 ++
    `Obligations.Damages.PerformanceAfterLiability.Matter ++ id.getId
  return mkConst n

variable [DecidableEq K] [DecidableEq P]
def grounds (m : Matter K P A) : List (Test K) :=
  [(kindImpl% byEnding) m,(kindImpl% byRefusal) m,(kindImpl% bySubstitute) m,m.byCompensation]

theorem actual (m : Matter K P A) (cut known : Moment)
    (clock : known.before cut = false) (day : m.performance.asOf = cut.day)
    (identity : m.file.ref = m.breach.ref ∧ m.contract = m.file.ref.contract ∧
      m.file.ref.debtor = m.performance.obligation.duty.debtor ∧
      m.file.ref.creditor = m.performance.obligation.duty.creditor)
    (started : cut.before m.file.ref.occurred = false) :
    (m.status cut known = .ok .retained ↔ ∀ g ∈ grounds m, g cut known = .ok none) ∧
    ((∃ why, m.status cut known = .ok (.released why)) ↔
      ∃ g ∈ grounds m, ∃ why, g cut known = .ok (some why)) := by
  obtain ⟨ref,contract,debtor,creditor⟩ := identity
  have eq : m.status cut known = scan (grounds m) cut known none := by
    simp [Matter.status,clock,day,← ref,contract,debtor,creditor,started,scan,grounds]
    repeat' first | rfl | split
  rw [eq,retained,released]
  simp

def test (n : Nat) : Test Nat := fun _ _ =>
  if n = 0 then .ok none else if n = 1 then .error .coverage else .ok (some .compensation)
def run (xs : List Nat) := scan (xs.map test) ⟨1,0⟩ ⟨1,0⟩ none
theorem unknown : run [1,0,0,0] = .error .coverage ∧
    run [1,0,0,2] = .ok (.released .compensation) := by constructor <;> rfl

end Obligations.Audit.BookReleaseKind
