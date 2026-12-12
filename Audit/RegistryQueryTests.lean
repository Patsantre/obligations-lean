import Audit.RegistryQueries
import Audit.RegistryArchiveTests
import Audit.SettlementSearchTests

namespace Obligations.Audit.RegistryQueryTests
open Consistency Composition LocalVariants RegistryQueries RegistryArchive RegistryArchiveTests

def isValue {T : Type} [DecidableEq T] (x v : T) := decide (x = v)

def ask (a : Case) (i : Bool) (x : Option Nat) :=
  query a (dated uses dates) [false,true] [()] (input a) i (isValue (T := Option Nat) x)

theorem hasAnswer (a : Case) (clean : Clean [] a) (i : Bool) (x : Option Nat) (b : Bool) :
    search a (dated uses dates)
      (restrictTo (dated uses dates) i (isValue (T := Option Nat) x) b)
      [false,true] [()] (input a) = true ↔
      ∃ out, Witness (RegistryArchive.model [] uses dates) a out ∧
        isValue (T := Option Nat) x (out.2 i) = b := by
  apply side a (dated uses dates) (fun v => Clean [] v ∧ Ready uses dates v)
    [false,true] [()] (input a) i (isValue (T := Option Nat) x) (fun _ => 0)
    (by intro j; cases j <;> decide) (by intro k; cases k; decide)
    (RegistryArchive.valid [] uses dates a clean (ready a))
  intro _ y z _ _ eq
  change y = z at eq
  rw [eq]

theorem dates_test :
    ask (file 4) false (some 7) = .conflict ∧
    ask (file 3) false (some 7) = .required ∧
    ask (file 3) true (some 6) = .excluded ∧
    ask (file 2) true (some 6) = .openBoth ∧
    ask {file 3 with cut := dates false} true none = .required := by decide

open SettlementSearchTests (penalty date)
def fine (reading : Penalty.MinimumUnitReading) (_ : Unit) : Use Unit Unit Unit (fun _ => Option Nat) :=
  ⟨⟨.security,4⟩,PUnit.unit,fun _ => True,
    fun a => ⟨penalty 1 0,a.cut,a.knownThrough,reading⟩,fun x _ => some x⟩

instance active (reading : Penalty.MinimumUnitReading) (i : Unit) :
    Decidable ((fine reading i).applies date) := isTrue trivial

def inspectFine (reading : Penalty.MinimumUnitReading) (x : Option (Option Nat)) :=
  query date (fine reading) [()] [()]
    (fun _ _ h => False.elim (Bool.noConfusion (show false = true from h)))
    () (isValue (T := Option (Option Nat)) x)

theorem book :
    inspectFine .bookGap (some none) = .required ∧
    inspectFine .bookGap none = .excluded ∧
    inspectFine .bookGap (some (some 0)) = .excluded ∧
    inspectFine .keepMinimum (some (some 1)) = .required ∧
    inspectFine .keepMinimum (some none) = .excluded := by decide

end Obligations.Audit.RegistryQueryTests
