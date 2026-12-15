import Audit.BookMixedRiskTests
import Audit.BookMitigateTests
namespace Obligations.Audit.BookZeroBase
open Damages CreditorConduct
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (r : Review K P) (cut known : Moment) (net prior : Nat)

def mismatch : Bool :=
  net + prior == 0 && !cut.before r.throughTime &&
    r.order.any fun o => !known.before o.known && (o.base != 0 || o.remaining != 0)

theorem visible :
    mismatch r cut known net prior = true ↔
      net = 0 ∧ prior = 0 ∧ cut.before r.throughTime = false ∧
        ∃ o, r.order = some o ∧ known.before o.known = false ∧
          (o.base ≠ 0 ∨ o.remaining ≠ 0) := by
  have z : net + prior = 0 ↔ net = 0 ∧ prior = 0 := by omega
  cases e : r.order <;> simp [mismatch,e,Option.any,z,and_assoc]

def enforce {X : Type} (result : Except (Issue K) X) : Except (Issue K) X :=
  match result with
  | .error e => .error e
  | .ok x => if mismatch r cut known net prior then .error (.conflictingEntry r.id) else .ok x

theorem accepted {X : Type} (result : Except (Issue K) X) (x : X) :
    enforce r cut known net prior result = .ok x ↔
      result = .ok x ∧ mismatch r cut known net prior = false := by
  cases result <;> cases e : mismatch r cut known net prior <;> simp [enforce,e]

theorem positive {X : Type} (result : Except (Issue K) X) (h : net + prior ≠ 0) :
    enforce r cut known net prior result = result := by
  cases result <;> simp [enforce,mismatch,h]

theorem hidden {X : Type} (result : Except (Issue K) X)
    (h : ∀ o, r.order = some o → known.before o.known = true) :
    enforce r cut known net prior result = result := by
  have e : mismatch r cut known net prior = false := by
    cases e : r.order with
    | none => simp [mismatch,e,Option.any]
    | some o => simp [mismatch,e,Option.any,h o e]
  cases result <;> simp [enforce,e]

end Obligations.Audit.BookZeroBase
