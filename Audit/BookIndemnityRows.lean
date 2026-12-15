import Audit.BookCaseKeyGround
import Audit.EvidenceCopies
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

structure Account where
  debt : String
  beneficiary : String
  face : Nat
  prior : Nat
  deriving DecidableEq

def room (a : Account) := a.face - a.prior

structure Body where
  bank : BookFill.Events.BankId String
  paid : Nat
  pool : String
  eligible : Nat
  deriving DecidableEq

abbrev Line := Entry String Body Nat
abbrev Book := List Line
abbrev Accounts := String → Account
abbrev Allocation := String → Nat

def debt (r : Line) := r.body.bank.2.2.2.1
def beneficiary (r : Line) := r.body.bank.2.2.2.2.2.1

def valid (a : Accounts) (r : Line) :=
  let z := a r.body.pool
  z.debt = debt r ∧ z.beneficiary = beneficiary r ∧ z.prior ≤ z.face ∧
    r.body.eligible ≤ r.body.paid ∧ r.value.getD 0 ≤ r.body.eligible

instance (a : Accounts) (r : Line) : Decidable (valid a r) := by unfold valid; infer_instance

def clean (a : Accounts) (xs : Book) :=
  Coherent xs ∧ (∀ r ∈ xs, valid a r) ∧
    ∀ r ∈ xs, ∀ s ∈ xs, r.body.bank = s.body.bank → r.key = s.key

def audit (a : Accounts) (xs : Book) :=
  EvidenceCopies.check xs && xs.all (fun r => decide (valid a r)) &&
    xs.all (fun r => xs.all (fun s => decide (r.body.bank = s.body.bank → r.key = s.key)))

theorem audit_exact (a : Accounts) (xs : Book) : audit a xs = true ↔ clean a xs := by
  simp only [clean,audit,Bool.and_eq_true,check_exact,List.all_eq_true,decide_eq_true_eq,and_assoc]

def total (pool : String) (f : Line → Nat) : Book → Nat
  | [] => 0
  | r::rs => (if r.body.pool = pool then f r else 0) + total pool f rs

def low (r : Line) := r.value.getD 0
def high (r : Line) := r.value.getD r.body.eligible
def gross (r : Line) := r.body.eligible
def cash (r : Line) := r.body.paid
def atKey (f : Allocation) (r : Line) := f r.key

def respects (r : Line) (f : Allocation) :=
  f r.key ≤ r.body.eligible ∧ ∀ n, r.value = some n → f r.key = n

theorem bounds (r : Line) (f : Allocation) (h : low r ≤ gross r) :
    respects r f ↔ low r ≤ f r.key ∧ f r.key ≤ high r := by
  unfold respects low high gross at *
  cases e : r.value <;> simp [e] at * <;> omega

theorem preserves_rows (xs : Book) (h : Coherent xs) (f : Allocation) :
    (∀ r ∈ compact xs, respects r f) ↔ ∀ r ∈ xs, respects r f := by
  apply preserves xs h
  intro x y cover hy
  obtain ⟨k,b,v⟩ := cover
  unfold respects at *
  rw [k,b] at hy
  refine ⟨hy.1,fun n hit => hy.2 n ?_⟩
  rcases v with none|eq
  · rw [none] at hit; contradiction
  exact eq.trans hit

theorem monotone (p : String) (f g : Line → Nat) (xs : Book)
    (h : ∀ r ∈ xs, f r ≤ g r) : total p f xs ≤ total p g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have u := h x (.head _)
    have v := ih (fun r m => h r (.tail _ m))
    rw [total,total]
    split <;> omega

end Obligations.Audit.BookIndemnity
