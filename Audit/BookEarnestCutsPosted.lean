import Audit.BookEarnestCutsLedger
namespace Obligations.Audit.BookEarnestCuts
open EarnestMoney EarnestMoney.Settlement SecurityPayment
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def afterReturns :=
  (BookCloseCuts.screened (BookPauseCuts.paid 17) 17 ⟨46,2⟩
    {BookCloseCuts.mandate 0 with repaid := [(⟨43,2⟩,5),(⟨44,2⟩,7)]}).map fun r =>
      (r.regular,r.repaid,r.onPrincipal)

def posted (first : Bool) (loss r : Nat) :=
  let f := security first loss r
  {f with journal := f.journal.take 2 ++
    ([⟨200,67,⟨43,2⟩,.receipt ⟨1,2,.money 7,5,.pay 17⟩⟩,
     ⟨200,68,⟨44,2⟩,.receipt ⟨1,2,.money 7,7,.pay 17⟩⟩] : List (Entry Nat Nat)) ++ f.journal.drop 2}

def result (first : Bool) (d r : Nat) :=
  ((posted first d r).atTime ⟨48,1⟩).map fun s =>
    (s.fund.toReturn,s.fund.used,balances s)

theorem reconciled :
    afterReturns = .ok (17,12,some ⟨1,2,.perform ⟨.money 7,5⟩⟩) ∧
    result true 30 6 = .ok (6,34,some 0,some 1) ∧
    result false 30 6 = .ok (6,34,some 1,some 0) ∧
    result true 55 6 = .ok (6,34,some 0,some 26) ∧
    result false 55 6 = .ok (6,34,some 5,some 21) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem postedTrace (b : Bool) (calendar : Nat → InterestForUse.Day)
    (rounding : CurrencyClause.Rounding) :
    (posted b 30 6).interestThrough 48 calendar rounding = .ok ⟨0,0⟩ := by
  have ok : ((posted b 30 6).history (.endOfDay 48)).toOption.isSome := by cases b <;> decide
  let h := ((posted b 30 6).history (.endOfDay 48)).toOption.get ok
  have read : (posted b 30 6).history (.endOfDay 48) = .ok h := by cases b <;> rfl
  rw [BookSecurityGaps.noInterest _ _ _ _ h read rfl]
  cases b <;> rfl


def remaining (original first : Bool) (r : Nat) := leftOver (40-r) 5 (damage original) first
def admissible (original first : Bool) (x y : Nat) :=
  ∃ r, r ≤ 40 ∧ balances (ledger first (40-r) 5 (damage original)) = (some x,some y)
def test (original first : Bool) (x y : Nat) :=
  let r := x+y+40-(5+damage original)
  decide (r ≤ 40 ∧ remaining original first r = (x,y))

theorem proved (original first : Bool) (x y : Nat) :
    test original first x y = true ↔ admissible original first x y := by
  have eq (z : Nat × Nat) : z = (x,y) ↔ z.1 = x ∧ z.2 = y := by cases z; simp
  simp only [test,decide_eq_true_eq,remaining,admissible,posting,Prod.mk.injEq,Option.some.injEq,eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨r,h,a,b⟩
    cases original <;> cases first <;> simp [leftOver,damage] at * <;> omega

theorem bothReadings (x y : Nat) :
    ((∃ first, admissible true first x y) ∧ (∃ first, admissible false first x y)) ↔
      ((x = 5 ∧ 15 ≤ y ∧ y ≤ 30) ∨ (x = 0 ∧ 20 ≤ y ∧ y ≤ 30)) := by
  have both (p : Bool → Prop) : (∃ b, p b) ↔ p false ∨ p true := by
    constructor
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  simp only [both,← proved,test,decide_eq_true_eq,remaining,damage,
    leftOver,Prod.mk.injEq]
  simp
  omega


end Obligations.Audit.BookEarnestCuts
