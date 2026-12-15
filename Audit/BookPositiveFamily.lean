import Audit.BookPositiveLedger
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open BookSemantic BookLedger BookFill.ChargeTests BookUnified
variable {I K : Type} (zs : I → Desk.Form String B) (held : I → Bool)
  (keys : I → K) (docs : I → Evidence String T)

def extractFile (f : Finale String) : File String := ⟨f.book,f.notice,f.assignment⟩

def fits (a : Input) (o : SheetFor a) (i : I) (x : FinalAnswers String) :=
  let z := a.history
  let f := revise (before a) (extractFile (zs i).fin)
  solves f (docs i) terms x ∧ balanced f x ∧
  finalBalance f counter (workAt z.part z.objected z.intact z.yes z.seq o)
    (tillAt z.part z.objected z.intact z.yes z.seq o) x ∧
  ∀ j, j ≠ .posting → j ≠ .bar → j ≠ .assigned →
    endAt z.part z.objected z.intact z.yes z.seq o j = finalView (before a) j (x j)

def timely (a : Input) (f : Finale String) :=
  (∃ cut, f.notice.delivered = some cut ∧ (before a).date.before cut = false) ∧
  f.assignment.retained = (before a).assignment.retained

theorem family105 (a : Input) (ha : BookSemantic.model.admissible a) (d : Int)
    (ok : archive zs held keys docs) :
    (∃ o, BookLedger.result a d o ∧ ∃ xs : I → FinalAnswers String, ∀ i, fits zs docs a o i (xs i)) ↔
      d ∈ solutions a.history.rows ∧ ∀ i, timely a (zs i).fin := by
  rw [BookLedger.list_exact a ha d]
  constructor
  · rintro ⟨o,h,xs,all⟩
    refine ⟨⟨o,h⟩,fun i => ?_⟩
    obtain ⟨valid,same⟩ := (any_file105 a d o h (extractFile (zs i).fin) (docs i)).mp
      ⟨xs i,all i⟩
    exact ⟨((exact_check ..).mp valid).1,same⟩
  rintro ⟨⟨o,h⟩,all⟩
  have found (i : I) : ∃ x, fits zs docs a o i x := by
    have original := ((consistent_iff ..).mp ok).2.1 i
    have computed := ((exact_check ..).mp ((supported_exact ..).mpr original)).2
    exact (any_file105 a d o h (extractFile (zs i).fin) (docs i)).mpr
      ⟨(exact_check ..).mpr ⟨(all i).1,computed⟩,(all i).2⟩
  exact ⟨o,h,fun i => (found i).choose,fun i => (found i).choose_spec⟩

def onTime (date : Moment) (amount : Nat) (f : Finale String) :=
  match f.notice.delivered with
  | none => false
  | some cut => !date.before cut && decide (f.assignment.retained = amount)

theorem time_exact (a : Input) (f : Finale String) :
    onTime (before a).date (before a).assignment.retained f = true ↔ timely a f := by
  cases h : f.notice.delivered <;> simp [onTime,timely,h]

variable [DecidableEq K]

def checkLedger (a : Input) (d : Int) (ids : List I) :=
  check zs held keys docs ids && decide (d ∈ solutions a.history.rows) &&
    ids.all (fun i => onTime (before a).date (before a).assignment.retained (zs i).fin)

theorem ledger_exact (a : Input) (ha : BookSemantic.model.admissible a) (d : Int)
    (ids : List I) (cover : ∀ i, i ∈ ids) :
    checkLedger zs held keys docs a d ids = true ↔ archive zs held keys docs ∧
      ∃ o, BookLedger.result a d o ∧ ∃ xs : I → FinalAnswers String, ∀ i, fits zs docs a o i (xs i) := by
  simp only [checkLedger,Bool.and_eq_true,check_exact zs held keys docs ids cover,
    decide_eq_true_eq,List.all_eq_true,time_exact]
  constructor
  · rintro ⟨⟨ok,mem⟩,all⟩
    exact ⟨ok,(family105 zs held keys docs a ha d ok).mpr ⟨mem,fun i => all i (cover i)⟩⟩
  rintro ⟨ok,found⟩
  obtain ⟨mem,all⟩ := (family105 zs held keys docs a ha d ok).mp found
  exact ⟨⟨ok,mem⟩,fun i _ => all i⟩

end Obligations.Audit.BookPositive
