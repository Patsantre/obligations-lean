import Audit.BookIntakeBoundary
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] {r : Profile}

open Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem alternate : complete (pair 15 18 18) (fun _ => false) sarbash :=
  (verdict_exact false 15 18 18).mp (by decide)

theorem each_legal (i : Bool) :
    ∃ v, ∃ s : Origin.Source String sarbash, Matches (pair 15 17 18 i) v s := by
  cases i
  · exact ((characterization _ _ _).mp example105).1 false
  exact ((characterization _ _ _).mp alternate).1 true

noncomputable def observedWorld (i : Bool) : World String Nat sarbash := by
  let p := pair 15 17 18 i
  let z := Desk.input (strip p) 0
  have original : describes z (strip p) := by
    refine ⟨rfl,?_,(checked_pair 15 17 18 i).till⟩
    cases i <;> rfl
  exact ⟨z,false,p,(each_legal i).choose,(each_legal i).choose_spec.choose,
    original,(each_legal i).choose_spec.choose_spec⟩

theorem bank_incompatible : ¬World.jointly observedWorld := by
  intro h
  apply bankConflict
  exact (characterization _ _ _).mpr ⟨each_legal,(World.exact _).mp h⟩

theorem even_unlocked :
    ¬World.jointly (fun w : { w : World String Nat sarbash // w.held = false } => w.val) := by
  intro h
  apply bank_incompatible
  exact (World.exact _).mpr fun i j =>
    (World.exact _).mp h ⟨observedWorld i,rfl⟩ ⟨observedWorld j,rfl⟩

end Desk
end Obligations.Audit.BookFill.Intake
