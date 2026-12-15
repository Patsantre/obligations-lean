import Audit.BookEarnestCutsShared
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (original first : Bool) (x y : Nat)

local notation "At" => BookEarnestCuts.shared part objected intact yes seq

theorem examples105 :
    At true true 0 1 ∧ At true false 1 0 ∧ At false true 0 26 ∧ At false false 5 21 ∧
    At true true 0 26 ∧ At true false 5 21 ∧ ¬ At false true 0 1 ∧ ¬ At false false 1 0 := by
  simp only [← decision105]
  decide

def withUse (o : Bool) (x y u : Nat) :=
  ∃ b r, r ≤ 40 ∧ remaining o b r = (x,y) ∧ (ledger b (40-r) 5 (damage o)).fund.used = u

theorem recoverBasis (u : Nat) (h : withUse original x y u) :
    u + x + y = 5 + damage original := by
  obtain ⟨b,r,_,eq,v⟩ := h
  have e := conserved b (40-r) 5 (damage original)
  unfold remaining at eq
  rw [eq,v] at e
  exact e

theorem uniqueBasis (u : Nat) (h : withUse true x y u) : ¬ withUse false x y u := by
  intro bad
  have e := (recoverBasis true x y u h).symm.trans (recoverBasis false x y u bad)
  contradiction

theorem finalReturn (u : Nat) :
    (small = .inr (0,u,8,some 0) ↔ u + 8 = 10) ∧
    (result true 30 0 = .ok (u,35,some 0,some 0) ↔ u + 35 = 40) := by
  have closed : result true 30 0 = .ok (5,35,some 0,some 0) := rfl
  rw [closure,closed]
  simp
  omega

theorem boundary105 (u : Nat) :
    (test original first x y = true ↔ At original first x y) ∧
    (withUse true x y u → ¬ withUse false x y u) ∧
    (((∃ b, At true b x y) ∧ (∃ b, At false b x y)) ↔
      ((x = 5 ∧ 15 ≤ y ∧ 30 ≥ y) ∨ (x = 0 ∧ 20 ≤ y ∧ 30 ≥ y))) ∧
    (((∃ b, possible true b x y) ∧ (∃ b, possible false b x y)) ↔
      (x = 17 ∧ 15 ≤ y ∧ y ≤ 30)) ∧
    ((small = .inr (0,u,8,some 0) ↔ u + 8 = 10) ∧
      (result true 30 0 = .ok (u,35,some 0,some 0) ↔ u + 35 = 40)) ∧
    (preliminary none).assess ⟨44,1⟩ = .error .specialLaw ∧
    kind revised ⟨46,1⟩ = .ok .advance ∧
    (undecided 6).atTime ⟨48,1⟩ = .error .allocation ∧
    snapshot true 30 6 = .ok (6,34,some 0,some 13) ∧
    result true 30 6 = .ok (6,34,some 0,some 1) := by
  exact ⟨decision105 ..,uniqueBasis x y u,ambiguous105 ..,ambiguous x y,finalReturn u,
    purpose.2.2.1,audit.2.2.2.1,records.2.2.2.2,records.1,reconciled.2.1⟩

end Obligations.Audit.BookEarnestCuts
