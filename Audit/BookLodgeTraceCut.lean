import Audit.BookLodgeTraceSteps
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

def notified (xs : Rows) := ∃ k, (k,Event.notifyCreditor) ∈ xs

theorem notice (d q : Cash v day) (xs : Rows) (h : replay d xs = .ok q) :
    q.notified = true ↔ d.notified = true ∨ notified xs := by
  induction xs generalizing d with
  | nil => cases h; simp [notified]
  | cons row xs ih =>
    obtain ⟨t,e⟩ := row
    cases a : d.step t e with
    | error err => simp [replay,a,Except.bind] at h
    | ok r =>
      have b : replay r xs = .ok q := by simpa [replay,a,Except.bind] using h
      rw [ih r b,(clock d r t e a).2]
      cases e <;> simp [notified,List.mem_cons,exists_or,or_assoc]

def current (d : Cash v day) : Prop := match d.phase with
  | .collected t _ | .returned t _ => t ≤ d.lastDay
  | _ => True

theorem step_current (d q : Cash v day) (t : Nat) (e : Event) (old : current d)
    (h : d.step t e = .ok q) : current q := by
  by_cases order : d.lastDay ≤ t
  · cases p : d.phase <;> cases e <;>
      simp [Entry.step,order,p,bind,Except.bind,pure,Except.pure] at h <;>
      try (cases h; simp [current,p] at old ⊢ <;> omega)
    all_goals split at h <;> try split at h
    all_goals cases h <;> simp [current]
  simp [Entry.step,order] at h

theorem replay_current (d q : Cash v day) (xs : Rows) (old : current d)
    (h : replay d xs = .ok q) : current q := by
  induction xs generalizing d with
  | nil => cases h; exact old
  | cons row xs ih =>
    cases a : d.step row.1 row.2 with
    | error err => simp [replay,a,Except.bind] at h
    | ok r =>
      exact ih r (step_current d r _ _ old a) (by simpa [replay,a,Except.bind] using h)

def credited (s : Stage) (amount : Nat) := if s = .returned then 0 else amount

def income (s : Stage) (amount : Nat) : Option (Payee × Nat) :=
  match s with
  | .returned => some (.debtor,amount)
  | .collected => some (.creditor,amount)
  | _ => none

theorem at_cut (d : Cash v day) (now yield : Nat) (past : d.lastDay ≤ now)
    (valid : current d) :
    d.credited now = credited (state d) d.principal ∧
    d.incomePaidTo now yield .sarbashProposal = income (state d) yield := by
  have begun := Nat.le_trans d.ordered past
  rw [DepositConsistency.credit_matches,DepositConsistency.income_matches]
  cases p : d.phase <;>
    simp [current,p,DepositConsistency.location,Nat.not_lt_of_ge begun,
      state,credited,income,DepositConsistency.income,DepositConsistency.credit] at valid ⊢
  all_goals simp [Nat.le_trans valid past,DepositConsistency.income,DepositConsistency.credit]

end Obligations.Audit.BookLodgeTrace
