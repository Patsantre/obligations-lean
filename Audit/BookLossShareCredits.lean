import Audit.BookLossShareBurden
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

variable (d : Division n face) (f : Fin n) (loss : Nat) (prior : Fin n → Nat)

def required (i : Fin n) := prior i - burden d f loss (fun _ => 0) i

theorem credit_iff (b : Fin n → Nat) (i : Fin n) :
    prior i ≤ burden d f loss b i ↔ required d f loss prior i ≤ b i := by
  simp only [required,burden,extra]
  omega

theorem simultaneous (many : 2 ≤ n) :
    (∃ b, bonus f loss b ∧ ∀ i, prior i ≤ burden d f loss b i) ↔
      (∀ i, required d f loss prior i ≤ spread f 1 i) ∧
        sumMembers n (required d f loss prior) ≤ loss % (n-1) := by
  let x := required d f loss prior
  let cap := spread f 1
  let r := loss % (n-1)
  simp only [credit_iff]
  constructor
  · rintro ⟨b,⟨u,v⟩,w⟩
    exact ⟨fun i => Nat.le_trans (w i) (u i),v ▸ RecourseAllocation.sum_le _ _ w⟩
  rintro ⟨u,v⟩
  have room := minus cap x u
  have t : sumMembers n cap = n-1 := by simp [cap,total]
  have lt : r < n-1 := Nat.mod_lt _ (by omega)
  change sumMembers n x ≤ r at v
  obtain ⟨a,c⟩ := fill_spec (fun i => cap i - x i) (r - sumMembers n x)
  rw [Nat.min_eq_left (by omega)] at c
  let z := fill n (fun i => cap i - x i) (r - sumMembers n x)
  refine ⟨fun i => x i + z i,⟨?_,?_⟩,fun i => Nat.le_add_right _ _⟩
  · intro i
    have e : z i ≤ cap i - x i := a i
    have m : x i ≤ cap i := u i
    change x i + z i ≤ cap i
    omega
  rw [plus]
  change sumMembers n z = r - sumMembers n x at c
  change sumMembers n x + sumMembers n z = r
  omega

def net (payer : Fin n) (b : Fin n → Nat) (i : Fin n) :=
  if i = payer then 0 else burden d f loss b i - prior i

theorem account (within : loss ≤ d.amount f) (payer : Fin n) (b : Fin n → Nat)
    (h : bonus f loss b) (own : prior payer = 0)
    (bounds : ∀ i, prior i ≤ burden d f loss b i) :
    sumMembers n (net d f loss prior payer b) + sumMembers n prior +
      burden d f loss b payer = face := by
  have e := minus (burden d f loss b) prior bounds
  rw [conserved d f loss within b h] at e
  have z := erase (fun i => burden d f loss b i - prior i) payer
  rw [own,Nat.sub_zero] at z
  unfold net
  rw [Nat.add_right_comm,show sumMembers n (fun i => if i = payer then 0 else burden d f loss b i - prior i) + burden d f loss b payer = _ from z]
  exact e

end Obligations.Audit.BookLossShare
