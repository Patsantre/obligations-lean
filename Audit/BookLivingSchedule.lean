import Audit.BookLivingGrowth
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

def chain (base : Nat) (old : Positive) (prior : Nat) :
    List Positive → List Nat → Prop
  | [], [] => True
  | x::xs, n::ns => max (base*x.val) (max base prior*old.val) = n*old.val ∧ chain base old n xs ns
  | _, _ => False

variable (p : Purpose) (direct : p ≠ .otherPayment) (base : Nat) (old : Positive)

def run (xs : List Positive) (initial : Nat × List Nat) :=
  (xs.map localLevel).foldlM (init := initial) fun (previous, amounts) level => do
    let next ← installmentAmount p base (.subsistence (localLevel old) level previous) none .exact
    return (next, next :: amounts)

def finishList (out : Except Issue (Nat × List Nat)) := do
  let (_, xs) ← out
  return xs.reverse

theorem run_iff (direct : p ≠ .otherPayment) (xs : List Positive) (prior : Nat) (acc ns : List Nat) :
    finishList (run p base old xs (prior,acc)) = .ok ns ↔
      ∃ ys, ns = acc.reverse ++ ys ∧ chain base old prior xs ys := by
  induction xs generalizing prior acc ns with
  | nil =>
    constructor
    · intro h
      exact ⟨[],by simpa using (Except.ok.inj (show Except.ok (ε := Issue) acc.reverse = .ok ns from h)).symm,trivial⟩
    rintro ⟨_|⟨y,ys⟩,rfl,h⟩
    · rw [List.append_nil]; rfl
    contradiction
  | cons x xs ih =>
    have step : run p base old (x::xs) (prior,acc) =
        match installmentAmount p base (standard old x prior) none .exact with
        | .error e => .error e
        | .ok n => run p base old xs (n,n::acc) := by
      simp only [run,List.map,List.foldlM,standard,bind,Except.bind,pure,Except.pure]
      cases installmentAmount p base (.subsistence (localLevel old) (localLevel x) prior) none .exact <;> rfl
    have eq (n : Nat) := indexed p direct base prior n old x none
    simp only [Option.getD,Nat.zero_mul,Nat.max_zero] at eq
    rw [step]
    cases e : installmentAmount p base (standard old x prior) none .exact with
    | error err =>
      constructor
      · intro h; contradiction
      rintro ⟨_|⟨y,ys⟩,_,h⟩
      · contradiction
      have g := (eq y).mpr h.1
      rw [e] at g
      contradiction
    | ok n =>
      have tail := ih n (n::acc) ns
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
      constructor
      · intro h
        obtain ⟨ys,a,b⟩ := tail.mp h
        exact ⟨n::ys,a,(eq n).mp e,b⟩
      rintro ⟨_|⟨y,ys⟩,a,h⟩
      · contradiction
      have g := (eq y).mpr h.1
      rw [e] at g
      cases Except.ok.inj g
      exact tail.mpr ⟨ys,a,h.2⟩

theorem schedule_iff (direct : p ≠ .otherPayment) (xs : List Positive) (prior : Nat) (ns : List Nat) :
    subsistenceSchedule p base (localLevel old) (xs.map localLevel) prior .exact = .ok ns ↔
      chain base old prior xs ns := by
  have t := run_iff p base old direct xs prior [] ns
  simp only [List.reverse_nil,List.nil_append,exists_eq_left'] at t
  exact t

end Obligations.Audit.BookLiving
