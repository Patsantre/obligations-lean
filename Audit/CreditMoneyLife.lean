import Audit.CreditMoneyCalendar

namespace Obligations.Audit.CreditMoneyLife
open CreditMoneyCatalog CreditMoneyScan CreditMoneyVersions CreditMoneyReplay
open CreditMoneyReadings CreditMoneySeries
open CreditMoneyRegistry (Reading)
open Surety
variable {P : Type} [DecidableEq P]
abbrev Single (k : Key P) := Version (fun _ : Unit => k)

def single (x : Slice P) (k : Key P) (e : Entry x k) : Single k :=
  ⟨x.book,⟨x.time,x.posts,x.law,fun _ => e.val,fun _ => e.property⟩⟩

variable {k : Key P}
def opens (v : Single k) := (v.frame.rows ()).history.schedule.opens

theorem starts (v : Single k) : (opens v).before v.frame.time = true := by
  let r := v.frame.rows ()
  have h := r.checked
  rw [CreditOperationReview.review] at h
  obtain ⟨d,found,rest⟩ := (LedgerInsert.seq ..).mp h
  have scope : CreditOperationReview.inScope v.frame.time d = true := by
    cases t : CreditOperationReview.inScope v.frame.time d
    · simp [t,pure,Except.pure] at rest
    rfl
  change r.history.schedule.opens.before v.frame.time = true
  rw [(v.book.history_preserves_facts _ _ _ _ _ found r.hist).2]
  exact (Bool.and_eq_true _ _ |>.mp scope).2

inductive State (k : Key P) where
  | waiting
  | live (v : Single k) (result : Report Unit)
  | archived

def closed (v : Single k) (r : Report Unit) :=
  due v.frame () = 0 ∧ (r ()).due = 0

def quiet : State k → State k → Prop
  | .waiting, .waiting => True
  | .live v r, .archived => closed v r
  | .archived, .archived => True
  | _,_ => False

def pause : State k → Option (State k)
  | .waiting => some .waiting
  | .live v r => if due v.frame () = 0 ∧ (r ()).due = 0 then some .archived else none
  | .archived => some .archived

theorem pause_iff (p q : State k) : pause p = some q ↔ quiet p q := by
  cases p <;> cases q <;> simp [quiet,pause,closed] <;> split <;> simp_all

def basis (p : State k) (v : Single k) (n : Nat) :=
  match p with
  | .waiting => n = before v.frame ()
  | .live u r => opens u = opens v ∧
      n + (change u v ()).fall = (r ()).due + (change u v ()).rise
  | .archived => False

def available (p : State k) (v : Single k) : Option Nat :=
  match p with
  | .waiting => some (before v.frame ())
  | .live u r =>
    let d := change u v ()
    let cap := (r ()).due + d.rise
    if opens u = opens v ∧ d.fall ≤ cap then some (cap - d.fall) else none
  | .archived => none

theorem amount_iff (p : State k) (v : Single k) (n : Nat) :
    available p v = some n ↔ basis p v n := by
  cases p with
  | waiting => simp [available,basis,eq_comm]
  | archived => simp [available,basis]
  | live u r =>
    simp only [available,basis]
    split
    · rename_i h
      simp [h.1]
      omega
    rename_i h
    simp
    intro eq
    exact fun bal => h ⟨eq,by omega⟩

def readyAt (s : Reading) (v : Single k) (n : Nat) : Bool :=
  if s = .designated then decide ((step v.frame).selected () ≤ n) else true

theorem ready_iff (s : Reading) (v : Single k) (n : Nat) :
    readyAt s v n = true ↔ ready (fun _ => n) (step v.frame) s := by
  cases s with
  | whole => simp [readyAt,ready]
  | designated =>
    have h := (onBook v.frame).1 rfl ()
    simp [readyAt,ready,h.2]
    exact ⟨fun le _ => le,fun h => h ()⟩

def payment (s : Reading) (v : Single k) (n : Nat) (r : Report Unit) :=
  ready (fun _ => n) (step v.frame) s ∧
  supports (inputs (fun _ => n) (step v.frame) s) v.frame.time s r

def applyMoney (s : Reading) (v : Single k) (n : Nat) : Option (State k) :=
  if readyAt s v n then some (.live v (line (fun _ => n) (step v.frame) s)) else none

theorem money_iff (s : Reading) (v : Single k) (n : Nat) (q : State k) :
    applyMoney s v n = some q ↔ ∃ r, payment s v n r ∧ q = .live v r := by
  unfold applyMoney
  split
  · rename_i h
    have ok := (ready_iff ..).mp h
    constructor
    · intro e
      exact ⟨_,⟨ok,(one _ _ _ ok _).mpr rfl⟩,(Option.some.inj e).symm⟩
    rintro ⟨r,⟨_,w⟩,rfl⟩
    rw [(one _ _ _ ok r).mp w]
  rename_i h
  constructor
  · intro impossible; contradiction
  rintro ⟨_,⟨ok,_⟩,_⟩
  exact False.elim (h ((ready_iff ..).mpr ok))

end Obligations.Audit.CreditMoneyLife
