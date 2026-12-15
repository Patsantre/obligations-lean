import Audit.BookRecoupExample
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

structure Band where
  n : Nat
  lo : Nat
  hi : Nat

def obey (f : Nat → Nat) (r : Band) := r.lo ≤ f r.n ∧ f r.n ≤ r.hi
def top (r : Band) : Point := ⟨r.n,r.hi⟩
def largest (limit : Nat) (rs : List Band) (n : Nat) := upper (rs.map top) n limit

theorem atMost (limit : Nat) (rs : List Band) (n k : Nat) :
    k ≤ largest limit rs n ↔ k ≤ limit ∧ ∀ r ∈ rs, k ≤ r.hi + (n-r.n) := by
  simp [largest,upper_ge,List.mem_map,top]

theorem upperBound (limit : Nat) (rs : List Band) (r : Band) (mem : r ∈ rs) :
    largest limit rs r.n ≤ r.hi := by
  have := ((atMost limit rs r.n _).mp (Nat.le_refl _)).2 r mem
  simpa using this

theorem regular (limit : Nat) (rs : List Band) : allowed (largest limit rs) := by
  intro n m
  apply Nat.sub_le_iff_le_add.mp
  rw [atMost]
  have h := (atMost limit rs n _).mp (Nat.le_refl _)
  exact ⟨Nat.le_trans (Nat.sub_le _ _) h.1,by
    intro r mem
    have := h.2 r mem
    omega⟩

theorem maximal (limit : Nat) (rs : List Band) (f : Nat → Nat)
    (a : allowed f) (bound : ∀ n, f n ≤ limit) (h : ∀ r ∈ rs, obey f r) (n : Nat) :
    f n ≤ largest limit rs n := by
  apply (atMost ..).mpr
  refine ⟨bound n,?_⟩
  intro r mem
  exact Nat.le_trans (a n r.n) (Nat.add_le_add_right (h r mem).2 _)

def checkBands (limit : Nat) (rs : List Band) :=
  rs.all fun r => decide (r.lo ≤ largest limit rs r.n)

theorem bands_iff (limit : Nat) (rs : List Band) :
    checkBands limit rs = true ↔
      ∃ f, allowed f ∧ (∀ n, f n ≤ limit) ∧ ∀ r ∈ rs, obey f r := by
  simp only [checkBands,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro pass
    exact ⟨_,regular limit rs,fun n => ((atMost limit rs n _).mp (Nat.le_refl _)).1,
      fun r mem => ⟨pass r mem,upperBound limit rs r mem⟩⟩
  rintro ⟨f,a,b,h⟩ r mem
  exact Nat.le_trans (h r mem).1 (maximal limit rs f a b h _)

end Obligations.Audit.BookRecoup
