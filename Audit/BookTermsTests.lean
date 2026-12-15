import Audit.BookTermsTable
import Audit.BookTermsParts
namespace Obligations.Audit.BookTerms
open Consistency Composition

open UnilateralExercise LeaseChange PerformanceCosts

def commercial (base : Nat) : Lease String :=
  ⟨⟨"аренда","арендодатель","арендатор",.both,
    fun _ => {clause := true, noticeDays := 2}⟩,base⟩

def raiseAt (base ask day : Nat) (m : Option Market) :=
  reviewIncrease (commercial base) ⟨.setRent ask,.received 3,true,false⟩ day m

theorem boundaries :
    raiseAt 100 110 4 none = .unchanged 100 ∧
    raiseAt 100 110 5 none = .evidenceMissing ∧
    raiseAt 100 110 5 (some ⟨200,220,by decide⟩) = .supported 110 ∧
    raiseAt 100 111 5 (some ⟨200,221,by decide⟩) = .excess 111 ∧
    raiseAt 100 100 5 none = .outsideExample := by decide

theorem gap_cases :
    reported ⟨false,false⟩ {clause := true} = none ∧
    reported ⟨true,false⟩ {clause := true} = some none ∧
    reported ⟨false,true⟩ {clause := true} = some (some .contract) := by decide

def incompatible : Evidence Unit := fun _ s =>
  match s with
  | .statute => some .debtor
  | .contract => some .creditor
  | _ => none

theorem reject_conflict : ¬ ∃ out, consistent incompatible out :=
  fun h => (assignment_exact _).mp h ⟨(),.statute,.contract,rfl,rfl⟩

theorem delivery_materials :
    consistent (fun (_ : Bool) _ => none) (fun _ => .debtor) := by
  rintro i r (⟨_,bad⟩|⟨_,rfl⟩)
  · contradiction
  rfl

end Obligations.Audit.BookTerms
