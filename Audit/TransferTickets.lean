import Audit.TransferDelta

namespace Obligations.Audit.TransferDelta
open CreditMoneyCatalog CreditOperations
open Surety (Moment)
variable {P : Type} [DecidableEq P]

def visible (b : Bundle P) (t : Moment) :=
  b.tickets.filter (fun a => !t.before a.wire.time)

def rows (b : Bundle P) (x : Slice P) :=
  x.book.records.filter (fun r => decide (r.target = b.link.origin.target) &&
    !x.time.before r.when && LedgerRow.perf r)

def matchesRow (t : Moment) (a : Ticket P) (r : Row P) : Bool :=
  decide (a.wire.id = r.id ∧ a.wire.time = r.when ∧ a.part = some r.extent) &&
    (Delay.together [r.ground.applies r.target t,r.happened.atTime t] == some true)

def recorded (t : Moment) (a : Ticket P) (r : Row P) :=
  a.wire.id = r.id ∧ a.wire.time = r.when ∧ a.part = some r.extent ∧
  Delay.together [r.ground.applies r.target t,r.happened.atTime t] = some true

theorem matches_iff (t : Moment) (a : Ticket P) (r : Row P) :
    matchesRow t a r = true ↔ recorded t a r := by
  simp [matchesRow,recorded,and_assoc]

def test (b : Bundle P) (x : Slice P) (f : Ledger P) (ws : List (Wire P)) : Bool :=
  ws.all (fun w => (visible b x.time).any (fun a => decide (a.wire = w))) &&
  (rows b x).all (fun r => (visible b x.time).any (fun a => matchesRow x.time a r)) &&
  (visible b x.time).all (fun a =>
    decide (a.wire ∈ ws) && fits b.link.origin.principal a.part &&
    decide (delta f a.wire.time = some (units b.link.origin.principal a.part)) &&
    (a.part.isNone || (rows b x).any (matchesRow x.time a)))

def correspondence (b : Bundle P) (x : Slice P) (f : Ledger P) (ws : List (Wire P)) :=
  (∀ w ∈ ws, ∃ a ∈ visible b x.time, a.wire = w) ∧
  (∀ r ∈ rows b x, ∃ a ∈ visible b x.time, recorded x.time a r) ∧
  ∀ a ∈ visible b x.time, a.wire ∈ ws ∧ fits b.link.origin.principal a.part = true ∧
    change f a.wire.time (units b.link.origin.principal a.part) ∧
    (a.part = none ∨ ∃ r ∈ rows b x, recorded x.time a r)

theorem test_iff (b : Bundle P) (x : Slice P) (f : Ledger P) (ws : List (Wire P)) :
    test b x f ws = true ↔ correspondence b x f ws := by
  have empty (a : Option Discharge.Extent) : a.isNone = true ↔ a = none := by cases a <;> simp
  simp only [test,correspondence,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq,matches_iff,delta_iff,Bool.or_eq_true,empty,and_assoc]

def inspect (b : Bundle P) (x : Slice P) : Bool :=
  match book b.link x.time with
  | none => false
  | some f =>
    match f.paymentRows x.time with
    | .error _ => false
    | .ok ws => test b x f ws

def aligned (b : Bundle P) (x : Slice P) :=
  ∃ f ws, book b.link x.time = some f ∧ f.paymentRows x.time = .ok ws ∧ correspondence b x f ws

theorem inspect_iff (b : Bundle P) (x : Slice P) :
    inspect b x = true ↔ aligned b x := by
  unfold inspect aligned
  cases book b.link x.time with
  | none => simp
  | some f =>
    cases eq : f.paymentRows x.time with
    | error e => simp [eq]
    | ok ws => simp [eq,test_iff]

def separate : List (Ticket P) → Bool
  | [] => true
  | a::xs => xs.all (fun y => decide (a.wire.id ≠ y.wire.id ∧ a.wire.time ≠ y.wire.time)) &&
    separate xs

theorem unique (xs : List (Ticket P)) (h : separate xs = true) (a b : Ticket P)
    (ma : a ∈ xs) (mb : b ∈ xs) (same : a.wire.id = b.wire.id ∨ a.wire.time = b.wire.time) :
    a = b := by
  induction xs with
  | nil => cases ma
  | cons c xs ih =>
    rw [separate,Bool.and_eq_true,List.all_eq_true] at h
    rcases List.mem_cons.mp ma with rfl|a'
    · rcases List.mem_cons.mp mb with rfl|b'
      · rfl
      obtain ⟨i,t⟩ := of_decide_eq_true (h.1 _ b')
      exact False.elim (same.elim i t)
    rcases List.mem_cons.mp mb with rfl|b'
    · obtain ⟨i,t⟩ := of_decide_eq_true (h.1 _ a')
      exact False.elim (same.elim (Ne.symm i) (Ne.symm t))
    exact ih h.2 a' b'

end Obligations.Audit.TransferDelta
