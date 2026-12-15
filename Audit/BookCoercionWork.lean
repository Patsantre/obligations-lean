import Audit.BookFillFinalProof
import Audit.BookRemediesTable
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings

/- С. 33. Ограничение относится к выполнению работы и услугам.
В прежней численной реконструкции препятствия были сняты. -/
inductive Reading where
  | author | hypotheticalOrder
  deriving DecidableEq

variable {P A : Type}

def workExclusion (s : ExceptionSource) : Prop := s = .natureOfDuty

def restrictWork [DecidableEq P] (j : WorkCase P) : WorkCase P :=
  { j with
    hearing := {j.hearing with excludes := fun s => j.hearing.excludes s ∨ workExclusion s}
    record := .noInKindOrder }

theorem exclusion (c : Case P A) (bar : ∃ s, c.excludesCoercion s) :
    (∀ p d x, ¬ c.MayDemandInKind p d x) ∧
    ∀ record : CourtRecord c, record = .noInKindOrder ∧ ∀ day, record.accrued day = 0 := by
  refine ⟨fun _ _ _ h => h.2.2 bar,?_⟩
  intro record
  cases record with
  | noInKindOrder => exact ⟨rfl,fun _ => rfl⟩
  | inKindOnly h | periodicAward h _ _ _ _ _ => exact False.elim (h.1.2 bar)

variable [DecidableEq P] (j : WorkCase P)

theorem restrict_valid (ok : WorkOK j) : WorkOK (restrictWork j) :=
  ⟨ok.hearingDay,ok.delay,ok.same,ok.liable,ok.possible,ok.paid⟩

theorem no_order (record : CourtRecord (BookElection.hearing j.file (restrictWork j).hearing)) :
    record = .noInKindOrder ∧ ∀ day, record.accrued day = 0 :=
  (exclusion (BookElection.hearing j.file (restrictWork j).hearing) ⟨.natureOfDuty,Or.inr rfl⟩).2 record

def job (mode : Reading := .author) : WorkCase String :=
  match mode with
  | .author => repair
  | .hypotheticalOrder => hypotheticalRepair

theorem valid (mode : Reading) : WorkOK (job mode) := by
  cases mode
  · exact repairOK
  · exact hypotheticalRepairOK

theorem continued_work (mode : Reading) : Continuation returned (job mode) := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem author_restriction : repair = restrictWork hypotheticalRepair := rfl

theorem original_assumption :
    (BookElection.hearing hypotheticalRepair.file hypotheticalRepair.hearing).BasisForOrder ∧
    hypotheticalRepair.record.accrued hypotheticalRepair.day = 9 ∧
    ¬ (BookElection.hearing (job .author).file (job .author).hearing).BasisForOrder := by
  refine ⟨?_,rfl,fun b => b.1.2 ⟨.natureOfDuty,.inr rfl⟩⟩
  exact ⟨⟨⟨by decide,by change 8 < 12; decide⟩,fun ⟨_,bad⟩ => bad⟩,trivial,fun h => h.1⟩

end Obligations.Audit.BookCoercion
