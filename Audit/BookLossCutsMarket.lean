import Audit.BookLossCutsFile
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

def breach : Breach String String := ⟨endWork.ref,.episode .liable⟩
def batch : Lot String := ⟨"секция","Тула","рубль",4,1000,.buy⟩
def differenceAt (s : Nat) :=
  (difference breach endWork batch (quotes s) (.deals true) (day 26) (day 30)).map Result.difference

theorem amount (s : Nat) :
    differenceAt s = .ok (2*(s-700)) := by
  change (Except.ok (0+2*1300+2*s+2*0-4*1000) : Except (Issue String) Nat) = _
  apply congrArg (Except.ok (ε := Issue String))
  omega

def paired (x y : Nat) : List BookSpread.Row :=
  [⟨.buy,1000,1300,x⟩,⟨.sell,1500,1000,y⟩]

theorem matchSum (x y s : Nat) :
    (∀ r ∈ paired x y, BookSpread.matchesRow r s) ↔
      s-700 = x ∧ 2000-s = y := by
  simp [paired,BookSpread.matchesRow,BookSpread.formula]
  omega

theorem compatible (x y : Nat) :
    BookSpread.check (paired x y) = true ↔
      (x = 0 ∧ 1300 ≤ y ∧ y ≤ 2000) ∨
      (y = 0 ∧ 1300 ≤ x) ∨ (x + y = 1300) := by
  rw [BookSpread.exact]
  simp only [matchSum]
  constructor
  · rintro ⟨s,h⟩
    omega
  · rintro (h|h|h)
    · exact ⟨2000-y,by omega⟩
    · exact ⟨700+x,by omega⟩
    · exact ⟨700+x,by omega⟩

theorem sample (s : Nat) :
    differenceAt s = .ok 1400 ↔ s = 1400 := by
  rw [amount,Except.ok.injEq]
  omega

theorem repeatHead (s : Nat) (rule : DamagesRule) :
    Cover.award (ledger rule) breach actual.id endWork batch (quotes s) (.deals true)
      (day 26) (day 30) Prod.mk = .error .scope :=
  BookPointLoss.repeated (ledger rule) breach actual.id endWork batch (quotes s) (.deals true) (day 26) (day 30) Prod.mk rfl

end Obligations.Audit.BookLossCuts
