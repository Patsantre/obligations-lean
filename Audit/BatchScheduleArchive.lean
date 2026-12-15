import Audit.BatchChronology

namespace Obligations.Audit.BatchScheduleArchive
open Consistency Composition Discharge Damages BatchTimeline BatchChronology BatchIdentityFields
open Surety (Moment)
variable {I P : Type} [DecidableEq P]
variable (s : Archive P) (b : Ledger P) (ref : Ref String P)

/-- Отдельная реконструкция для цены по графику. Денежная база берётся
на границе дня из графика. Зачёты и препятствия учитывает bindAccount. -/
def due (day : Nat) : Option Nat := do
  let d ← (b.findDuty (Target.ofRef ref)).toOption
  let part := (d.case.schedule.portions .atEvent ⟨day,s.order ref day⟩).2
  let n := part.hi - part.lo
  if n = 0 then none else some n

def archive : Archive P :=
  {s with terms := fun r =>
    let t := s.terms r
    {t with incident := {t.incident with breachOn := due s b r}}}

theorem opening (d : Duty String P) (found : b.findDuty (Target.ofRef ref) = .ok d) (day : Nat) :
    let part := (d.case.schedule.portions .atEvent ⟨day,s.order ref day⟩).2
    (((archive s b).terms ref).incident.breachOn day).getD 0 = part.hi - part.lo := by
  simp [archive,due,found,Except.toOption]
  split <;> simp_all

variable (req : I → Request P) (cut : Moment) (es : List (Event P))
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List BatchPayments.Answer)

theorem integrated (clock : ordered a.knownThrough es)
    (run : replay a.history.2 a.history.1 es = some rs)
    (valid : (BatchFields.model (queries (archive s (updateBook a.history.1 es rs)) req) cut).admissible
      (finalCase es a rs)) :
    ∃ x, Witness (BatchChronology.model (archive s (updateBook a.history.1 es rs)) req cut es) a (rs,x) := by
  obtain ⟨x,w⟩ := BatchIdentityFields.realizable _ _ _ _ valid
  exact ⟨x,(BatchChronology.exact ..).mpr ⟨clock,run,w⟩⟩

end Obligations.Audit.BatchScheduleArchive
