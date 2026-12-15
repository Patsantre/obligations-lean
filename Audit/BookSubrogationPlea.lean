import Audit.BookSubrogationTrace
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def possible (c : Counterclaim K P) (k : K) (debtor creditor : P) (day : Nat)
    (received : K → Nat) := c.available k debtor creditor day - received c.id

theorem once (h : Pleas K P) (c : Counterclaim K P) (other : Nat) (a b : P)
    (day gross prior : Nat) (received : K → Nat)
    (e : h.direct = .itemized c other) :
    h.recoverable a b day true prior gross received =
      gross - possible c h.secured a b day received - other ∧
    h.recoverable a b day false prior gross received =
      if h.invokesSetoff then gross - possible c h.secured a b day received else gross := by
  simp [Pleas.recoverable,e,possible,Nat.sub_sub]

theorem survives (h : Hearing K P) (t : Terms K P) (day : Nat) (ds : List (Debt K P))
    (rs : List (Receipt K)) (loss : Option (K × Impairment)) :
    t.amount day ds rs loss (some {h with contractualBan := true, debtorPosition := .admittedDebt}) =
    t.amount day ds rs loss (some {h with contractualBan := false, debtorPosition := .waivedObjections}) := rfl

/-- Two possible uses of one counterclaim. No actual declaration is assumed. -/
def shared (a b budget x y : Nat) :=
  ∃ u v, u ≤ a ∧ v ≤ b ∧ u+v = min budget (a+b) ∧ x = a-u ∧ y = b-v

theorem shared_iff (a b budget x y : Nat) :
    shared a b budget x y ↔ x ≤ a ∧ y ≤ b ∧ x+y = a+b-budget := by
  constructor
  · rintro ⟨u,v,h,k,g,rfl,rfl⟩
    omega
  rintro ⟨h,k,g⟩
  exact ⟨a-x,b-y,by omega⟩

theorem separate_iff (a b budget : Nat) :
    shared a b budget (a-budget) (b-budget) ↔
      a = 0 ∨ b = 0 ∨ budget = 0 ∨ a+b ≤ budget := by
  rw [shared_iff]
  omega

theorem can_refuse (a b budget x : Nat) :
    (∃ y, shared a b budget x y) ↔ a-budget ≤ x ∧ x ≤ min a (a+b-budget) := by
  simp only [shared_iff]
  constructor
  · rintro ⟨y,h,k,g⟩
    omega
  intro h
  exact ⟨a+b-budget-x,by omega⟩

end Obligations.Audit.BookSubrogation
