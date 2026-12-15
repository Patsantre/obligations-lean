import Audit.BookPointLossEnd
import Audit.BookSemanticTests
namespace Obligations.Audit.BookSharedHistory
open BookSemantic BookUnified BookBeneficiary
variable {I : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def coherent (xs : I → List Point) :=
  ∀ i j, ∀ x ∈ xs i, ∀ y ∈ xs j, fits x y

def bounds (xs : I → List Point) (n b : Nat) :=
  ∀ i, ∀ x ∈ xs i, x.attributable ≤ b + (x.reimbursed-n)

theorem minimum (p : Nat → Prop) (b : Nat) (hb : p b) :
    ∃ n, p n ∧ ∀ k, p k → n ≤ k := by
  induction b using Nat.strongInductionOn with
  | ind b ih =>
    by_cases small : ∃ k, k < b ∧ p k
    · obtain ⟨k,lt,hk⟩ := small
      exact ih k lt hk
    exact ⟨b,hb,fun k hk => Nat.le_of_not_lt fun lt => small ⟨k,lt,hk⟩⟩

/- Не требуется конечность числа источников. Ограничены лишь наблюдаемые доли. -/
theorem common (xs : I → List Point) (cap : Nat)
    (limit : ∀ i, ∀ x ∈ xs i, x.attributable ≤ cap) :
    (∃ f, allowed f ∧ ∀ i, extendsRows f (xs i)) ↔ coherent xs := by
  constructor
  · rintro ⟨f,mono,h⟩ i j x hx y hy
    unfold fits
    rw [← h i x hx,← h j y hy]
    exact mono _ _
  intro ok
  have enough (n : Nat) : bounds xs n cap := fun i x hx =>
    Nat.le_trans (limit i x hx) (Nat.le_add_right ..)
  let f := fun n => Classical.choose (minimum _ cap (enough n))
  have spec (n) : bounds xs n (f n) ∧ ∀ k, bounds xs n k → f n ≤ k :=
    Classical.choose_spec (minimum _ cap (enough n))
  refine ⟨f,?_,?_⟩
  · intro n m
    apply (spec n).2
    intro i x hx
    have := (spec m).1 i x hx
    omega
  intro i x hx
  have lo := (spec x.reimbursed).1 i x hx
  have hi := (spec x.reimbursed).2 x.attributable (fun j y hy => ok j i y hy x hx)
  omega

end Obligations.Audit.BookSharedHistory
