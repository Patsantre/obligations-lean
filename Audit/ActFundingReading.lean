import Audit.ActFundingAudit

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
open Penalty (MinimumUnitReading)

abbrev Review (K P I T : Type) := Assessment (Files K P I T) MinimumUnitReading

def applyReading (b : Review K P I T) : Case K P I T :=
  let src := fun i =>
    let s := b.history.src i
    {s with hearing := {s.hearing with assessment := {s.hearing.assessment with reading := b.reading}}}
  ⟨{b.history with src},b.cut,b.knownThrough,()⟩

variable (resolve : A → I) (ws : List (Wire K P A))

def uniform (T : Type) : Model (Files K P I T) MinimumUnitReading
    (Rule (T := T)) (I × T) (Answers K I T → Prop) (Answers K I T) where
  admissible b := (model resolve ws T).admissible (applyReading b)
  possible b := (model resolve ws T).possible (applyReading b)
  derives b := (model resolve ws T).derives (applyReading b)
  satisfies := (model resolve ws T).satisfies
  gap b := (model resolve ws T).gap (applyReading b)

theorem uniform_joint : JointlyRealizable (uniform resolve ws T) :=
  fun b h => joint resolve ws (applyReading b) h

variable (b : Review K P I T) (i : I) (t : T)

theorem single_reading :
    ((file (applyReading b) i t).hearing.assessment).reading = b.reading := rfl

theorem uniform_audit (ids : List I) (times : List T)
    (cover : ∀ i, i ∈ ids) (all : ∀ t, t ∈ times) :
    audit resolve (applyReading b) ws ids times = true ↔ (uniform resolve ws T).admissible b :=
  audit_iff _ _ _ _ _ cover all

def minimum :=
  let h := (b.history.src i).hearing.assessment.history
  h.accrued.amount = 1 ∧ h.floor = 0

theorem gap_iff :
    (uniform resolve ws T).gap b (i,t) ↔ b.reading = .bookGap ∧ minimum b i := by
  let h := (b.history.src i).hearing.assessment.history
  change (CourtAwardRange.awards h.accrued.amount h.floor b.reading).admits none ↔
    b.reading = .bookGap ∧ h.accrued.amount = 1 ∧ h.floor = 0
  unfold CourtAwardRange.awards
  split
  · simp [CourtAwardRange.Awards.admits]; omega
  · split
    · cases b.reading <;> simp [CourtAwardRange.Awards.admits] <;> omega
    · simp [CourtAwardRange.Awards.admits]; omega

variable (ok : (uniform resolve ws T).admissible b) (out : Answers K I T)
  (w : Witness (uniform resolve ws T) b out)

theorem book (r : b.reading = .bookGap) (m : minimum b i) :
    (result (applyReading b) i t out).choice = none ∧ (out i).2 t = none ∧
      ∀ k, ledger ((out i).2 t) k = none :=
  ActPaymentModel.missing _ (show sound resolve (applyReading b) ws from ok).1 out
    ((witness_iff resolve ws _ ok out).mp w) i t ((gap_iff resolve ws b i t).mpr ⟨r,m⟩)

theorem reconstruction (r : b.reading = .keepMinimum) (m : minimum b i) :
    (result (applyReading b) i t out).choice = some 1 ∧ ((out i).2 t).isSome := by
  let a := applyReading b
  let x := result a i t out
  have act : ArchiveCalendar.AtDate (file a i t) (dates a i t) x := w.2 .award (i,t) _ rfl
  have row : validRow (file a i t) (dates a i t) x ((out i).2 t) := w.2 .posting (i,t) _ rfl
  let h := (b.history.src i).hearing.assessment.history
  have adm : (CourtAwardRange.awards h.accrued.amount h.floor b.reading).admits x.choice := act.1
  change h.accrued.amount = 1 ∧ h.floor = 0 at m
  rw [m.1,m.2,r] at adm
  have e : x.choice = some 1 := by
    cases z : x.choice with
    | none => rw [z] at adm; exact False.elim adm
    | some n =>
      rw [z] at adm
      change 1 ≤ n ∧ n ≤ 1 at adm
      exact congrArg some (Nat.le_antisymm adm.2 adm.1)
  refine ⟨e,?_⟩
  cases z : (out i).2 t with
  | some => rfl
  | none =>
    rw [z] at row
    have impossible := e.symm.trans row.2.1
    contradiction

end Obligations.Audit.ActFunding
