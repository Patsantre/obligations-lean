import Audit.BookStartFamily
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

open BookElection BookFill BookFill.ChargeTests BookCoercion
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "F" => BookCashElectionTests.file
local notation "D" => BookCashElectionTests.file.requested

structure Version where
  course : Course
  origin : course.formed = (F).formed
  maturity : course.due = (F).deadline
  rule : Policy

def preservesClaim (v : Version) :=
  ∀ b, v.course.start = some b →
    (F).deadline < b ∧ (v.rule = .byDeadline ∨ D < b)

theorem survives (v : Version) :
    state v.course v.rule D = .claimMain ↔ preservesClaim v := by
  have late : v.course.due < D := v.maturity.symm ▸ (F).missed
  rw [claim_iff,and_iff_right late,← Bool.not_eq_true,started,v.maturity]
  have miss := (F).missed
  unfold preservesClaim
  cases v.rule <;> simp <;> constructor
  all_goals intro h b e; specialize h b e; omega

variable (mode : Reading) (y : Block.values (workBlock String))

def demandAt (v : Version) :=
  ∃ o, Witness (model (pair F)) (checkAt v.course D v.rule) o ∧
    ∀ p, (model (pair F)).satisfies o (.demand p) true ↔ y .substitute = some p

def compared :=
  ∀ p, (claim F .confirmedFacultative p ↔ y .substitute = some p) ∧
    (claim F .severalUnresolved p ↔ y .substitute = some p ∨ y .choice = some p)

local notation "H" => Block.solved (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited) BookReadings.sarbash
    (workBlock String) (workSource (job mode)) y

theorem compared_exact (h : H) : compared y := by
  obtain ⟨_,ch,s,_⟩ := work_read (job mode) _ _ y (valid mode) h
  have main : y .substitute = some (pair F).main := by cases mode <;> exact s
  have other : y .choice = some (pair F).substitute := by cases mode <;> exact ch
  intro p
  rw [main,other,presumption,presumption]
  change (_ ↔ (some (pair F).main : Option (Content Act)) = some p) ∧
    (_ ↔ (some (pair F).main : Option (Content Act)) = some p ∨
      (some (pair F).substitute : Option (Content Act)) = some p)
  simp only [Option.some.injEq]
  simp [eq_comm]

theorem demand_iff (h : H) (v : Version) :
    demandAt y v ↔ preservesClaim v := by
  have main := ((compared_exact mode y h (pair F).main).1).mp
    ((presumption ..).mpr (.inl rfl))
  rw [← survives]
  constructor
  · rintro ⟨o,w,g⟩
    have e : o = state v.course v.rule D := w.1
    exact e.symm.trans ((((g _).mpr main).mp rfl).1)
  intro e
  have l : v.course.due < D := v.maturity.symm ▸ (F).missed
  refine ⟨.claimMain,(unified _ _ (admissible _ _ _ l _) _).mpr e.symm,?_⟩
  intro p
  rw [main]
  change (true = true ↔ State.claimMain = .claimMain ∧ p = (pair F).main) ↔
    (some (pair F).main : Option (Content Act)) = some p
  simp only [Option.some.injEq,true_iff,true_and]
  exact eq_comm

end Obligations.Audit.BookStart
