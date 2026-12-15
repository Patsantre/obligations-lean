import Audit.BookAwardQuery
import Audit.BookAwardSpans
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
variable (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat)
local notation "D" => allocation e cash
local notation "A" => awardDue e cash k
local notation "J" => junior e cash

local notation "Verified" => supportedAward part objected intact yes seq e cash

theorem credit105 (valid : k ≤ 150) (s : Stage) :
    decideAward e cash k = some s ↔ Verified k s := by
  rw [supported_iff _ _ _ _ _ _ _ _ everyCredit valid,
    stageExact _ _ _ _ _ _ _ _ everyCredit valid]

theorem unique105Award (valid : k ≤ 150) :
    (∃ s, Verified k s ∧ ∀ t, Verified k t → t = s) ↔ priced e :=
  uniqueAwardCase _ _ _ _ _ _ _ _ everyCredit valid

theorem unknown105 (s : Stage) :
    ((queryAward e cash s).1 = true ↔ ∃ k, k ≤ 150 ∧ Verified k s) ∧
    ((queryAward e cash s).2 = true ↔ ∀ k, k ≤ 150 → Verified k s) :=
  queryCorrect _ _ _ _ _ _ _ everyCredit s

theorem preserve105 :
    (k ≤ 150 ∧ activeAward part objected intact yes seq e cash k continued) ↔
      priced e ∧ J ≤ 550 ∧ k = 550 - max 400 J :=
  preserve350 _ _ _ _ _ _ _ _ everyCredit

theorem uncertain105 :
    ((∃ k, k ≤ 150 ∧ updatedAward part objected intact yes seq e cash k) ∧
      (∃ k, k ≤ 150 ∧ closedAward part objected intact yes seq e cash k)) ↔
      priced e ∧ 750 ≤ J ∧ J < 900 :=
  unresolvedPath _ _ _ _ _ _ _ everyCredit

theorem due105 (live : J < 1000) (n : Nat) :
    (possibleDue e cash n ↔ beforeRival e cash - 150 ≤ n ∧ n ≤ beforeRival e cash) ∧
    ((∀ k, k ≤ 150 → awardData D k n) ↔ 900 ≤ J ∧ n = 0) :=
  ⟨dueRange e cash everyCredit live n,certainDue e cash everyCredit live n⟩

theorem estate105 (valid : k ≤ 150) :
    (∃ r, recalculate D k = some r ∧ activeAward part objected intact yes seq e cash k r ∧
      reconciled r A ∧ (estateInput r).ledger.debt.claim.quantity = A - 250 ∧
      amountsAfter r = some (A - 270,some (min 50 (A - 270)))) ↔
    priced e ∧ J + k < 900 := by
  constructor
  · rintro ⟨r,_,out,_⟩
    obtain ⟨price,_,_,pos⟩ := activeAmount _ _ _ _ _ _ _ _ everyCredit valid _ out
    exact ⟨price,(awardBounds e cash k valid).2.1.mp pos⟩
  rintro ⟨price,lt⟩
  have live : J < 1000 := by omega
  have pos := (awardBounds e cash k valid).2.1.mpr lt
  obtain ⟨r,run,st,link⟩ := creditChain e cash k (awardPaid e cash k everyCredit valid live) pos
  have active := buildActive part objected intact yes seq e cash k price live r st.1 link
  refine ⟨r,run,active,st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,last⟩ := st
  exact last

theorem fullAgreement (s : Stage) :
    Verified 150 s ↔ mailedCase part objected intact yes seq e cash s := by
  rw [← credit105 _ _ _ _ _ _ _ _ (Nat.le_refl 150),fullCredit,mailed105]

end Obligations.Audit.BookEarlySale
