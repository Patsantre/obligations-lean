import Audit.BookCoDebtors
import Audit.DepositConsistency
import Audit.SolidaryCreditorConsistency

namespace Obligations.Audit.BookLodging
open Deposit Consistency Composition SolidaryCreditors
open Surety (Moment)
variable {v : Venue} {day : Nat}
abbrev Cash (v : Venue) (day : Nat) := Entry .money v day

def replay (d : Cash v day) : List (Nat × Event) → Except Issue (Cash v day)
  | [] => .ok d
  | (t,e)::tail => (d.step t e).bind fun next => replay next tail

private theorem fixed {d next : Cash v day} {t : Nat} {e : Event}
    (ok : d.step t e = .ok next) :
    next.principal = d.principal ∧ next.edition = d.edition ∧ d.lastDay ≤ next.lastDay := by
  by_cases ordered : d.lastDay ≤ t
  · cases phase : d.phase <;> cases e <;>
      simp [Entry.step,ordered,phase,bind,Except.bind,pure,Except.pure] at ok <;>
      try (cases ok; exact ⟨rfl,rfl,ordered⟩)
    all_goals split at ok <;> try split at ok
    all_goals cases ok <;> exact ⟨rfl,rfl,ordered⟩
  · simp [Entry.step,ordered] at ok

theorem preserved {d last : Cash v day} {rows : List (Nat × Event)}
    (ok : replay d rows = .ok last) :
    last.principal = d.principal ∧ last.edition = d.edition ∧ d.lastDay ≤ last.lastDay := by
  induction rows generalizing d with
  | nil => cases ok; exact ⟨rfl,rfl,Nat.le_refl _⟩
  | cons row tail ih =>
    cases h : d.step row.1 row.2 with
    | error err => simp [replay,h,Except.bind] at ok
    | ok next =>
      have rest : replay next tail = .ok last := by simpa [replay,h,Except.bind] using ok
      obtain ⟨a,b,c⟩ := fixed h
      obtain ⟨x,y,z⟩ := ih rest
      exact ⟨x.trans a,y.trans b,Nat.le_trans c z⟩

structure Instruction (v : Venue) where
  edition : Edition
  basis : Basis
  amount : Nat
  rows : List (Nat × Event)
  yieldAmount : Nat
  reading : IncomeReading
  asOf : Nat

def submit (day : Nat) (i : Instruction v) : Option (Cash v day) := do
  let d ← lodge i.edition .money v i.basis day i.amount
  (replay d i.rows).toOption

theorem accepted {i : Instruction v} {d : Cash v day} (yes : submit day i = some d) :
    route i.edition .money v i.basis = .ordinaryDeposit ∧ d.principal = i.amount ∧ d.edition = i.edition := by
  unfold submit at yes
  cases h : lodge i.edition .money v i.basis day i.amount with
  | none => simp [h] at yes
  | some start =>
    cases r : replay start i.rows with
    | error err => simp [h,r,Except.toOption] at yes
    | ok last =>
      have eq : last = d := by simpa [h,r,Except.toOption] using yes
      subst last
      obtain ⟨a,b,_⟩ := preserved r
      unfold lodge at h
      split at h
      · rename_i valid
        cases h
        exact ⟨valid,a,b⟩
      · contradiction

end Obligations.Audit.BookLodging
