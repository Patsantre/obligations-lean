import Audit.BookSyncOptions
namespace Obligations.Audit.BookSync
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}

open Examples (locked paperwork series)
local notation "Z" => form actual
local notation "L" => locked false

theorem summaries (i : Idx) :
    BookPositive.summarize (Z i) (L i) = some (row (series i) false) := by
  obtain ⟨src,all,_⟩ := Examples.infinite105
  have old := (Desk.summary_exact (paperwork i) false sarbash (row (series i) false)).mpr
    ⟨series i,⟨Examples.originals i,_,src i,(all i).choose_spec⟩,rfl⟩
  unfold form
  rw [common]
  exact ((extends_old ..).mp old).1

theorem in_time (a : Input) (i : Idx) : timely a (Z i).fin := by
  rcases i with ⟨_,b⟩
  cases b <;> exact ⟨⟨BookCashRaceTests.t,rfl,rfl⟩,totals.1.trans rfl⟩

theorem infinite105 (a : Input) (ha : BookSemantic.model.admissible a) (d : Int) :
    solution Z L version attached a d ↔ d ∈ solutions a.history.rows ∧ d = 17 := by
  constructor
  · intro h
    have b := (forced _ _ _ _ _ _ h (summaries (15,true))).2 rfl 17 rfl
    exact ⟨((system_iff _ _ _ _ _ _ ha).mp h).2.1,b.symm⟩
  rintro ⟨mem,rfl⟩
  apply (system_iff _ _ _ _ _ _ ha).mpr
  refine ⟨live105.1,mem,in_time a,?_⟩
  intro i
  rw [summaries]
  rcases i with ⟨n,b⟩
  cases b <;> rfl

def history := BookSemantic.sample .author [firstRecord]

theorem selection (d : Int) :
    solution Z L version attached history d ↔ d = 17 := by
  rw [infinite105 history (BookSemantic.nonempty .author)]
  exact and_iff_right_of_imp (by rintro rfl; change (17 : Int) ∈ solutions [firstRecord]; decide)

theorem separation :
    (∃ o, BookLedger.result history 20 o ∧ ∃ xs : Idx → FinalAnswers String,
      ∀ i, BookPositive.fits Z attached history o i (xs i)) ∧
    ¬solution Z L version attached history 20 := by
  exact ⟨(family105 _ _ _ _ _ (BookSemantic.nonempty _) _ live105.1).mpr
    ⟨show (20 : Int) ∈ solutions [firstRecord] by decide,in_time _⟩,
    fun h => (by decide : (20 : Int) ≠ 17) ((selection _).mp h)⟩

end Obligations.Audit.BookSync
