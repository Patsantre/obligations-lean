import Audit.BookCaseKeyRead
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)

open BookSync (filing key file freeze history)
local notation "X" => row (Examples.series (15,false)) false

theorem case_iff (d : Int) (refs : Unit → Ref) :
    criterion (second 15) (freeze false) key file history d refs ↔
      d ∈ solutions [firstRecord] ∧ agree primary (mainRow d) (refs ()) X := by
  have known := (consistent_iff ..).mp (BookSync.submitted 15 false)
  constructor
  · rintro ⟨mem,_,_,_,rs,read,pairs⟩
    have orig := (join ..).mp pairs
    have id : rs () = X := Option.some.inj ((read ()).symm.trans (sample_read 15 false))
    exact ⟨mem,id ▸ orig.2 ()⟩
  rintro ⟨mem,align⟩
  refine ⟨mem,fun _ => BookSync.in_time history (15,false),known.2.1,known.2.2,
    fun _ => X,fun _ => sample_read 15 false,(join ..).mpr ⟨?_,fun _ => align⟩⟩
  intro i j
  exact weaken _ _ _ _ ⟨fun _ _ _ h g => Option.some.inj (h.symm.trans g),
    fun _ _ _ h g => Option.some.inj (h.symm.trans g)⟩

theorem distinct105 (d : Int) :
    full (second 15) (freeze false) key file history d ↔ d ∈ solutions [firstRecord] := by
  rw [full_iff _ _ _ _ history _ (BookSemantic.nonempty .author),case_iff]
  refine and_iff_left ⟨?_,?_⟩
  · intro _ _ _ _ h
    cases h
  intro e
  exact (distinct (congrArg Prod.fst e).symm).elim

theorem merged105 (d : Int) :
    BookSync.full (second 15) (freeze false) key file history d ↔ d = 17 := by
  rw [prior _ _ _ _ history _ (BookSemantic.nonempty .author),case_iff]
  constructor
  · rintro ⟨_,eq⟩
    have e : (mainRow d).loss = (X).loss := rfl
    exact eq.2 (Prod.ext rfl e) d 17 rfl rfl
  rintro rfl
  exact ⟨by decide,weaken _ _ _ _ ((Desk.agrees_exact ..).mp (by rfl))⟩

theorem separation :
    full (second 15) (freeze false) key file history 20 ∧
    ¬BookSync.full (second 15) (freeze false) key file history 20 :=
  ⟨(distinct105 20).mpr (by decide),fun h => (by decide : (20 : Int) ≠ 17) ((merged105 _).mp h)⟩

theorem court_preserved (d : Int) :
    ¬full (second 15) (freeze true) key file history d := by
  intro h
  obtain ⟨_,_,_,_,rs,read,pairs⟩ :=
    (full_iff _ _ _ _ history _ (BookSemantic.nonempty .author)).mp h
  have id := Option.some.inj ((read ()).symm.trans (sample_read 15 true))
  have front := ((join ..).mp pairs).2 ()
  rw [id] at front
  have impossible : some 16 = some 15 := front.1 (Prod.ext same_court.symm rfl) _ _ rfl rfl
  contradiction

end Obligations.Audit.BookCaseKey
