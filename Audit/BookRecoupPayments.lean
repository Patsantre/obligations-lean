import Audit.BookRecoupBands
namespace Obligations.Audit.BookRecoup
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

structure Credit where
  reimbursed : Nat
  bank : Nat
  principal : Nat
  expense : Nat
  deriving DecidableEq

def start : Credit := ⟨0,0,0,0⟩
def step (a b : Credit) : Bool :=
  decide (a.reimbursed ≤ b.reimbursed ∧ a.bank ≤ b.bank ∧
    a.principal ≤ b.principal ∧ a.expense ≤ b.expense)

def inOrder : Credit → List Credit → Bool
  | _,[] => true
  | a,b::xs => step a b && inOrder b xs

def last : Credit → List Credit → Credit
  | a,[] => a
  | _,b::xs => last b xs

def follows (a b : Credit) :=
  a.reimbursed ≤ b.reimbursed ∧ a.bank ≤ b.bank ∧
    a.principal ≤ b.principal ∧ a.expense ≤ b.expense

theorem monotone (a : Credit) (xs : List Credit) (h : inOrder a xs = true) :
    ∀ u ∈ a::xs, follows u (last a xs) := by
  induction xs generalizing a with
  | nil => simp [last,follows]
  | cons b xs ih =>
    simp only [inOrder,step,Bool.and_eq_true,decide_eq_true_eq] at h
    intro u mem
    rcases List.mem_cons.mp mem with rfl|m
    · have next := ih b h.2 b (.head _)
      simp only [last,follows] at next ⊢
      omega
    exact ih b h.2 _ m

def payment (r : Credit) : Band := ⟨r.reimbursed,r.principal,50-r.bank⟩
def fixed (p : Point) : Band := ⟨p.reimbursed,p.attributable,p.attributable⟩

def sources (xs : List Point) (d : Int) :=
  anchors 450 50 (⟨420,burden d⟩ :: xs)

def bands (xs : List Point) (d : Int) (cs : List Credit) :=
  (sources xs d).map fixed ++ cs.map payment

def covers (f : Nat → Nat) (e : Nat) (a : Credit) :=
  a.reimbursed ≤ 420 ∧ a.bank + f a.reimbursed ≤ 50 ∧
    a.principal ≤ f a.reimbursed ∧ a.expense ≤ e

def viable (xs : List Point) (d : Int) (cs : List Credit) (e : Nat) :=
  inOrder start cs = true ∧ (last start cs).bank ≤ d.toNat ∧ ∃ f, consistent 450 50 xs f ∧ f 420 = burden d ∧
    ∀ a ∈ cs, covers f e a

def test (xs : List Point) (d : Int) (cs : List Credit) (e : Nat) :=
  inOrder start cs && decide ((last start cs).bank ≤ d.toNat) &&
    ((cs.all fun a => decide (a.reimbursed ≤ 420 ∧ a.bank ≤ 50 ∧ a.expense ≤ e)) &&
    checkBands 50 (bands xs d cs))

theorem exact_rows (f : Nat → Nat) (xs : List Point) (d : Int) (cs : List Credit) :
    (∀ r ∈ bands xs d cs, obey f r) ↔
      (extendsRows f (anchors 450 50 xs) ∧ f 420 = burden d) ∧
        ∀ a ∈ cs, a.principal ≤ f a.reimbursed ∧ f a.reimbursed ≤ 50-a.bank := by
  simp only [bands,ChoiceLossBook.mem_append,List.mem_map,or_imp,forall_and,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  have one (p : Point) : obey f (fixed p) ↔ f p.reimbursed = p.attributable :=
    ⟨fun h => Nat.le_antisymm h.2 h.1,fun h => ⟨Nat.le_of_eq h.symm,Nat.le_of_eq h⟩⟩
  simp only [one,sources,extendsRows,anchors,List.mem_cons,or_imp,forall_and,forall_eq]
  change (_ ∧ ∀ a ∈ cs, a.principal ≤ f a.reimbursed ∧ f a.reimbursed ≤ 50-a.bank) ↔ _
  simp only [forall_and,and_assoc,and_comm,and_left_comm]

end Obligations.Audit.BookRecoup
