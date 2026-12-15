import Audit.BookAccessoryCutsPool
namespace Obligations.Audit.BookAccessoryCuts
open Security BookAccessory PluralObligation
open BookMatrix (fill fill_spec plus minus)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] {m n : Nat}

variable (p : Position K P) (s : Sources K m n) (allowed : Nat) (x : Payments m n)

def empty (m n : Nat) : Payments m n := fun _ _ => 0

theorem possible (k : Nat) :
    (∃ x, safe p s allowed x ∧ total x = k) ↔ k ≤ limit p s allowed := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact bound _ _ _ _ h
  intro le
  have ez (i : Fin m) : sumMembers n (empty m n i) = 0 := (sumConstant n 0).trans (Nat.mul_zero _)
  have z : total (empty m n) = 0 := by simp [total,ez,sumConstant]
  have h : safe p s allowed (empty m n) := by
    simp [safe,fits,z,ez,empty]
  obtain ⟨y,e,t⟩ := (next p s allowed _ h k).mpr (by rw [z,Nat.zero_add];exact le)
  exact ⟨_,e,by rw [totalAdd,z,t,Nat.zero_add]⟩

def terms (i : Instrument K) :=
  (∀ b k, i.backing p = .accessory b k ↔ i.recognizes p.id p.basis = true ∧
    i.method ≠ .independentGuarantee ∧ p.basis = b ∧ 0 < k ∧ amount i p = k) ∧
  (i.effective = false → capacity p i = 0 ∧ i.backing p = .absent) ∧
  (p.balance = 0 → i.backing p =
    if i.recognizes p.id p.basis ∧ i.method = .independentGuarantee
    then .independentTerms else .absent)

def certified :=
  (∀ i, terms p i) ∧
  (∀ k, (∃ x, safe p s allowed x ∧ total x = k) ↔ k ≤ limit p s allowed) ∧
  ∀ x, safe p s allowed x →
    (p.balance - total x) + total x = p.balance ∧
    (∀ i j, (s.terms i j).effective = false → x i j = 0) ∧
    ∀ q, (∃ y, safe p s allowed (add x y) ∧ total y = q) ↔
      total x + q ≤ limit p s allowed

theorem certify : certified p s allowed := by
  refine ⟨fun i => ⟨collateral i p,fun h => ⟨invalid p i h,?_⟩,closed i p⟩,
    possible _ _ _,fun x h => ⟨?_,?_,next _ _ _ _ h⟩⟩
  · exact (Prod.mk.inj (invalidSecurityLeavesPrincipal i p id h)).2
  · have a := h.2
    have b := p.withinBalance
    omega
  intro i j e
  exact Nat.eq_zero_of_le_zero ((invalid p _ e) ▸ (h.1 i).1.1 j)

open PerformanceTerm
variable (a : Installments K P) (cal : Calendar) (term : Term) (day : Nat)

def alternative :=
  let r := loanPosition a (.invalid term) cal day
  r.basis = .restitution ∧ r.balance = (a.position day).balance ∧
  certified r s r.due ∧
  ∀ i : Instrument K, ∀ k, i.backing r = .accessory .restitution k ↔
    i.effective = true ∧ i.securedId = a.id ∧
    (i.method ≠ .penalty ∨ i.penaltyAgreedForRestitution = true) ∧
    i.method ≠ .independentGuarantee ∧ 0 < k ∧ amount i (a.position day) = k

theorem invalidLoan : alternative s a cal term day :=
  ⟨rfl,rfl,certify _ _ _,fun i k => (restitution a cal term day i k).2.2⟩

end Obligations.Audit.BookAccessoryCuts
