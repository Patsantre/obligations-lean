import Audit.BookLivingRegisterModes
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def sum (xs : List Wire) (d : Nat) := xs.foldr (fun t n => visibleAmount t d + n) 0

theorem plus (xs : List Wire) (t : Wire) (d : Nat) :
    sum (xs ++ [t]) d = sum xs d + visibleAmount t d := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    unfold sum at *
    rw [List.cons_append,List.foldr,List.foldr,ih,Nat.add_assoc]

theorem pass (a : Award Nat) (xs : List Wire) (d : Nat)
    (state : Nat × Ledger) (t : Wire) :
    (xs ++ [t]).foldlM (a.postTransfer d) state =
      (xs.foldlM (a.postTransfer d) state).bind (fun z => a.postTransfer d z t) := by
  induction xs generalizing state with
  | nil =>
    simp only [List.nil_append,List.foldlM]
    simp only [pure,Except.pure,Except.bind]
    cases a.postTransfer d state t <;> rfl
  | cons k xs ih =>
    rw [List.cons_append,List.foldlM,List.foldlM]
    cases a.postTransfer d state k with
    | error e => rfl
    | ok z => exact ih z

variable (x : Case) (mode : Mode)
def past (d : Nat) := (plan x.2.award mode).ledgerThrough x.2.previous d
def book (i : Option Nat) (d : Nat) :=
  (file x mode i).award.ledgerThrough (file x mode i).transfers d

theorem notVisible (i : Option Nat) (d : Nat) (early : ∀ k, i = some k → d < k) :
    book x mode i d = past x mode d := by
  have idle (s : Nat × Ledger) :
      (plan x.2.award mode).postTransfer d s (transfer x i) = .ok s := by
    cases s
    cases i with
    | none => rfl
    | some k =>
      have h := early k rfl
      simp [Award.postTransfer,transfer,BankPayment.Wire.performanceDay,h,pure,Except.pure]
  unfold book past file Award.ledgerThrough
  dsimp only
  rw [pass]
  cases x.2.previous.foldlM ((plan x.2.award mode).postTransfer d) (0, Ledger.mk ⟨0,0⟩ 0) with
  | error e => rfl
  | ok s => simp [Except.bind,idle]

theorem previousError (i : Option Nat) (d : Nat) (e : Issue)
    (err : past x mode d = .error e) : book x mode i d = .error e := by
  unfold book past file Award.ledgerThrough at *
  dsimp only at *
  rw [pass]
  cases k : x.2.previous.foldlM ((plan x.2.award mode).postTransfer d) (0, Ledger.mk ⟨0,0⟩ 0) <;>
    simp [k,Except.bind,bind,pure,Except.pure] at err ⊢
  exact err

theorem sameBook (i j : Option Nat) (d : Nat) :
    observed (file x mode i) d = observed (file x mode j) d ↔ book x mode i d = book x mode j d := by
  constructor
  · intro eq
    have u := congrArg (fun z : Snapshot => read z.journal) eq
    simp only [observed,readTag] at u
    exact u
  intro eq
  unfold book file at eq
  simp only [observed,due,file,eq]

theorem separated (i j d : Nat) (shown : i ≤ d) (future : d < j) (pos : 0 < paid x) :
    observed (file x mode (some i)) d ≠ observed (file x mode (some j)) d ↔
      ∃ l, past x mode d = .ok l := by
  rw [Ne,sameBook,notVisible _ _ (some j) d (by intro k h;cases h;exact future)]
  cases k : past x mode d with
  | error e => simp [previousError x mode (some i) d e k]
  | ok l =>
    simp only [Except.ok.injEq,exists_eq',iff_true]
    intro same
    have a := ledger_conserves (file x mode (some i)) d l same
    have b := ledger_conserves ⟨plan x.2.award mode,x.2.previous⟩ d l k
    change bookedTotal l = sum (x.2.previous ++ [transfer x (some i)]) d at a
    change bookedTotal l = sum x.2.previous d at b
    have paidNow : visibleAmount (transfer x (some i)) d = paid x := by
      simp [visibleAmount,transfer,BankPayment.Wire.performanceDay,Option.any,shown]
    rw [plus,paidNow] at a
    omega

end Obligations.Audit.BookLivingRegister
