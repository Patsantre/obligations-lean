import Audit.BookFilingDeadline
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

open Lean in
elab "examImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.GuaranteeReview 0 ++
    `Obligations.IndependentGuarantee.Examination ++ id.getId
  return mkConst n

abbrev join := examImpl% bothArrived
def later (x y : Moment) := if x.before y then y else x

theorem computed (a b : Arrival) : join a b = match a,b with
    | .waiting,_ | _,.waiting => .waiting
    | .atTime x,.atTime y => .atTime (later x y)
    | _,_ => .unknown := by cases a <;> cases b <;> rfl

theorem lub (a b t : Moment) :
    BookDispatch.le (later a b) t ↔ BookDispatch.le a t ∧ BookDispatch.le b t := by
  unfold later
  split <;> simp [BookDispatch.le,Surety.Moment.before] at * <;> omega

theorem ext_time (a b : Moment)
    (h : ∀ t, BookDispatch.le a t ↔ BookDispatch.le b t) : a = b := by
  have ab := (h b).mpr (by simp [BookDispatch.le])
  have ba := (h a).mp (by simp [BookDispatch.le])
  cases a; cases b
  simp [BookDispatch.le] at *
  omega

theorem comm (a b : Arrival) : join a b = join b a := by
  cases a <;> cases b <;> try rfl
  simp [computed]
  apply ext_time
  intro t
  rw [lub,lub,and_comm]

theorem assoc (a b c : Arrival) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  simp [computed]
  apply ext_time
  intro t
  simp only [lub,and_assoc]

theorem idem (a : Arrival) : join a a = a := by
  cases a <;> simp [computed,later,Surety.Moment.before]

end Obligations.Audit.BookExamination
