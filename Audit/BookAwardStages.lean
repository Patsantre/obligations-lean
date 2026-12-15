import Audit.BookAwardActive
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

open BookSanctionTests Origin PerformanceInKind BookReadings Consistency

def closedAward :=
  adviceOnly e cash ∧ awardData D k 0 ∧
  (¬ ∃ r, PathOK r ∧ creditLink e cash k r) ∧
  ∃ a acct, TillLink (atCounter policy) (bill e a) ∧ (∃ z, Replay e cash a z D) ∧
    TitleOK limited D provedIV endDate enteredIV acct ∧ sameDocument limited D provedIV endDate enteredIV ∧
    ∀ r, PathOK r → paidRows r part objected intact yes seq e cash a acct

theorem closedAward_iff (all : span allCredits 1 601) (ok : k ≤ 150) :
    closedAward part objected intact yes seq e cash k ↔ priced e ∧ J < 1000 ∧ A = 0 := by
  constructor
  · rintro ⟨ad,data,_,a,_,_,rep,_⟩
    have live := (adviceOnly_iff ..).mp ad
    exact ⟨⟨a,((replay ..).mp rep).1⟩,live,awardUnique (awardPaid e cash k all ok live) data⟩
  rintro ⟨⟨a,okPrice⟩,live,eq⟩
  obtain ⟨acct,valid,doc⟩ := (document_iff e cash).mpr live
  have data := awardPaid e cash k all ok live
  rw [eq] at data
  have counter : TillLink (atCounter policy) (bill e a) :=
    ⟨(counter_open policy (.inr (.inr rfl)) checked).checked,rfl,rfl,rfl⟩
  refine ⟨(adviceOnly_iff ..).mpr live,data,?_,a,acct,counter,(replay ..).mpr ⟨okPrice,rfl⟩,valid,doc,?_⟩
  · rintro ⟨r,h,_,_,_,_,_,_,_,_,credit⟩
    exact Nat.ne_of_gt h.positive (awardUnique credit data)
  intro r hr
  exact buildPaid _ _ _ _ _ _ _ _ _ _ hr okPrice (readyToSell e cash live) valid doc

theorem awardBounds (ok : k ≤ 150) :
    (A = 350 ↔ k + max 400 J = 550) ∧
    (0 < A ↔ J + k < 900) ∧
    (A = 0 ↔ 900 ≤ J + k) ∧
    (A = 350 ↔ (J ≤ 400 ∧ k = 150) ∨ (400 < J ∧ J + k = 550)) := by
  rw [due_eq]
  omega

def outcomeFor : Stage → Prop
  | .unchanged => activeAward part objected intact yes seq e cash k continued
  | .revise => ¬ activeAward part objected intact yes seq e cash k continued ∧
      updatedAward part objected intact yes seq e cash k
  | .paid => closedAward part objected intact yes seq e cash k
  | .absent => emptyCase part objected intact yes seq e cash

def awardStage :=
  if J = 1000 then Stage.absent
  else if J + k ≥ 900 then Stage.paid
  else if k + max 400 J = 550 then Stage.unchanged
  else Stage.revise

def decideAward :=
  if checkPrice e then some (awardStage e cash k) else none

theorem stageExact (all : span allCredits 1 601) (ok : k ≤ 150) (s : Stage) :
    decideAward e cash k = some s ↔ outcomeFor part objected intact yes seq e cash k s := by
  have eq : decideAward e cash k = some s ↔ priced e ∧ awardStage e cash k = s := by
    unfold decideAward
    rw [← check_iff]
    cases checkPrice e <;> simp
  rw [eq]
  have cap := (amounts e cash).1
  obtain ⟨same,positive,zero,_⟩ := awardBounds e cash k ok
  cases s <;> simp only [outcomeFor,fixedAward_iff _ _ _ _ _ _ _ _ all ok,
    updatedAward_iff _ _ _ _ _ _ _ _ all ok,closedAward_iff _ _ _ _ _ _ _ _ all ok,
    absent91,same,positive,zero]
  all_goals
    by_cases p : priced e
    · simp only [p,true_and,awardStage]
      split <;> first | (simp; omega) | (split <;> first | (simp; omega) | (split <;> simp <;> omega))
    · simp [p]

end Obligations.Audit.BookEarlySale
