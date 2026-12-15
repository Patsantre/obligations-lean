import Audit.BookReleaseKindTests
namespace Obligations.Audit.BookRepair
open Damages
open BookRestored (ref date)
open Surety (Moment)

def day (d : Nat) : Moment := ⟨d,0⟩
def yes (d : Nat) := ClaimTransfer.Statutory.Evidence.decided true (day d)

def review (a b : Nat) : CreditorConduct.Review String String :=
  {ref,id := "решение",currency := "рубль",target := .head "A",throughTime := day 23,
   evidenceClosed := some (day 23),reasons := [.increasedLoss (yes 23) (yes 23)],
   order := some ⟨a,b,day 23⟩}

def dossier (a b later : Nat) (together : Bool) : File String String :=
  let first : Head String := ⟨"A",day 23,yes 23,
    .actual (.reviewedExpense (if together then a+later else a) date (day 23) a)⟩
  {BookRestored.file 0 0 0 with
    heads := if together then [first] else [first,BookRestored.head "B" later]
    creditorConduct := [review a b]}

def run (a b later returned : Nat) (together : Bool) :=
  ((dossier a b later together).assessLoss [BookRestored.restored "A" returned] date date).map Loss.net

theorem before : SystematicLiability.reviewedRepair 25 = .ok 130 ∧
    SystematicLiability.itemizedClaim 25 = .ok 130 := by constructor <;> rfl
theorem after : run 100 80 50 100 true = .ok 30 ∧ run 100 80 50 100 false = .ok 50 := by
  constructor <;> rfl

end Obligations.Audit.BookRepair
