import Audit.RepeatedAwards
import Audit.ReceiptHistory

namespace Obligations.Audit.AwardCredits
open Consistency Composition PaymentAllocation PaymentDischargeConsistency Damages
open Surety (Moment)

structure State where
  due : Amounts
  extra : Nat
  deriving DecidableEq

def summary (b : Amounts) (p d : Nat) : State :=
  ⟨⟨b.first-p-(d-b.second),b.second-d-(p-b.first)⟩, p+d-b.total⟩

def step (s : State) (side : Side) (n : Nat) : State :=
  let b := s.due
  let left := match side with
    | .first => Amounts.mk (b.first-n) (b.second-(n-b.first))
    | .second => Amounts.mk (b.first-(n-b.second)) (b.second-n)
  ⟨left,s.extra+(n-b.total)⟩

def input (cut known : Moment) (s : State) (side : Side) (n : Nat) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨s.due,n,.firstThen side⟩,cut,known,()⟩

def agrees (cut known : Moment) (s : State) (side : Side) (n : Nat) (next : State) :=
  ∃ o, Witness combined (input cut known s side n) o ∧
    next.due.first = o.2 (.debt .first) ∧ next.due.second = o.2 (.debt .second) ∧
    next.extra = s.extra + o.2 .unapplied

theorem step_exact (cut known : Moment) (clock : known.before cut = false)
    (s : State) (side : Side) (n : Nat) (next : State) :
    agrees cut known s side n next ↔ next = step s side n := by
  let a := input cut known s side n
  have valid : settlement.admissible a := ⟨clock,Nat.min_le_right _ _,trivial⟩
  obtain ⟨o,w,both,paid⟩ := combined_covers_payment a valid
  have alloc : (Order.firstThen side).Allows s.due (min n s.due.total) o.1 := w.1.1
  have l : o.2 (.debt .first) + o.1.first = s.due.first := both .first
  have r : o.2 (.debt .second) + o.1.second = s.due.second := both .second
  change o.2 .unapplied + o.1.total = n at paid
  have eq : step s side n =
      ⟨⟨o.2 (.debt .first),o.2 (.debt .second)⟩,s.extra + o.2 .unapplied⟩ := by
    cases side <;> simp only [step,Order.Allows,Amounts.total,State.mk.injEq,Amounts.mk.injEq] at * <;> omega
  constructor
  · rintro ⟨v,q,x,y,z⟩
    have same := combined_outcome_unique a q.1 w.1
    subst v
    rw [eq,← x,← y,← z]
  · rintro rfl
    rw [eq]
    exact ⟨o,w,rfl,rfl,rfl⟩

theorem increment (b : Amounts) (p d n : Nat) :
    step (summary b p d) .first n = summary b (n+p) d ∧
    step (summary b p d) .second n = summary b p (n+d) := by
  simp only [step,summary,Amounts.total,State.mk.injEq,Amounts.mk.injEq]
  omega

variable {K P : Type}

def target : Credit K → Option Side
  | .paidPenalty => some .first
  | .paidDamages => some .second
  | _ => none

def applyRow (s : State) (r : Receipt K P) :=
  match target r.credit with
  | none => s
  | some side => step s side r.amount

def run (b : Amounts) : List (Receipt K P) → State
  | [] => ⟨b,0⟩
  | r :: rs => applyRow (run b rs) r

inductive Trace (cut known : Moment) (b : Amounts) : List (Receipt K P) → State → Prop
  | start : Trace cut known b [] ⟨b,0⟩
  | skip {r : Receipt K P} {rs s} (prior : Trace cut known b rs s)
      (other : target r.credit = none) : Trace cut known b (r :: rs) s
  | post {r : Receipt K P} {rs s side next} (prior : Trace cut known b rs s)
      (purpose : target r.credit = some side)
      (w : agrees cut known s side r.amount next) : Trace cut known b (r :: rs) next

theorem trace_iff (cut known : Moment) (clock : known.before cut = false)
    (b : Amounts) (rs : List (Receipt K P)) (s : State) :
    Trace cut known b rs s ↔ s = run b rs := by
  constructor
  · intro t
    induction t with
    | start => rfl
    | skip _ h ih => simp [run,applyRow,h,ih]
    | post _ h w ih => rw [(step_exact _ _ clock ..).mp w]; simp [run,applyRow,h,ih]
  · rintro rfl
    induction rs with
    | nil => exact .start
    | cons r rs ih =>
      rw [run,applyRow]
      cases h : target r.credit with
      | none => exact .skip ih h
      | some side => exact .post ih h ((step_exact _ _ clock ..).mpr rfl)

theorem run_exact [DecidableEq K] (b : Amounts) (rs : List (Receipt K P)) :
    run b rs = summary b (sumCredits rs .paidPenalty) (sumCredits rs .paidDamages) := by
  induction rs with
  | nil => simp [run,summary,sumCredits]
  | cons r rs ih =>
    rw [run,ih,DefaultInterestConsistency.credit_cons,DefaultInterestConsistency.credit_cons]
    cases h : r.credit <;> simp [applyRow,h,target,(increment ..).1,(increment ..).2]

theorem balance [DecidableEq K] (b : Amounts) (rs : List (Receipt K P)) :
    (run b rs).due.total + sumCredits rs .paidPenalty + sumCredits rs .paidDamages =
      b.total + (run b rs).extra := by
  rw [run_exact]
  simp only [summary,Amounts.total]
  omega

theorem registered :
    Paragraphs.Specializes PaymentConsistency.distribution (Paragraphs.entry ⟨.performance,14⟩).statement ∧
    Paragraphs.Specializes settlement (Paragraphs.entry ⟨.termination,1⟩).statement :=
  ⟨.direct,.direct⟩

theorem same_totals [DecidableEq K] (b : Amounts) (xs ys : List (Receipt K P))
    (p : sumCredits xs .paidPenalty = sumCredits ys .paidPenalty)
    (d : sumCredits xs .paidDamages = sumCredits ys .paidDamages) :
    run b xs = run b ys := by rw [run_exact,run_exact,p,d]

theorem swap [DecidableEq K] (b : Amounts) (xs ys : List (Receipt K P)) (x y : Receipt K P) :
    run b (xs ++ x :: y :: ys) = run b (xs ++ y :: x :: ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append,run_exact,DefaultInterestConsistency.credit_cons]
    rw [Nat.add_left_comm (if x.credit == .paidPenalty then x.amount else 0),
        Nat.add_left_comm (if x.credit == .paidDamages then x.amount else 0)]
  | cons r rs ih => exact congrArg (fun s => applyRow s r) ih

end Obligations.Audit.AwardCredits
