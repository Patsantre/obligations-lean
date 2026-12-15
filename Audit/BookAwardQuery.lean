import Audit.BookAwardUnknown
import Audit.BookAwardRisk
import Audit.BookAwardEvidenceSpans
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

open Consistency Composition

def sameRisk (d : Distribution) :=
  receiptFacts d ∧ riskFromReceipt d = riskValue limited d provedIV endDate enteredIV ∧
  Witness (AssignmentRiskConsistency.model String String Unit)
    (riskAt limited d provedIV endDate enteredIV) (earnedRisk d)

theorem sameRisk_iff : sameRisk D ∧ documented D ↔ J < 1000 := by
  constructor
  · exact fun h => (document_iff ..).mp h.2
  intro live
  have proof := gapFor e cash everyReceipt live
  have doc := (document_iff ..).mpr live
  obtain ⟨acct,title,matchesDoc⟩ := doc
  exact ⟨⟨proof,riskAgreement _ acct title proof⟩,acct,title,matchesDoc⟩

def supportedAward (s : Stage) :=
  outcomeFor part objected intact yes seq e cash k s ∧
  if s = .absent then ¬ documented D else
    sameRisk D ∧ documented D ∧ awardData D k (A)

local notation "Out" => outcomeFor part objected intact yes seq e cash
local notation "Proved" => supportedAward part objected intact yes seq e cash

theorem supported_iff (all : span allCredits 1 601) (ok : k ≤ 150) (s : Stage) :
    Proved k s ↔ Out k s := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  have law := ((awardLaw _ _ _ _ _ _ _ _ all ok s).mp h).2
  split
  next absent =>
    subst s
    change J = 1000 at law
    rw [document_iff,law]
    decide
  next active =>
    have live : J < 1000 := by
      cases s <;> simp only [stageLaw] at law <;> first | contradiction | omega
    obtain ⟨risk,doc⟩ := (sameRisk_iff e cash).mpr live
    exact ⟨risk,doc,awardPaid e cash k all ok live⟩

def mayTest (j : Nat) : Stage → Bool
  | .unchanged => decide (j ≤ 550)
  | .revise => decide (j < 900)
  | .paid => decide (750 ≤ j ∧ j < 1000)
  | .absent => decide (j = 1000)

def mustTest (j : Nat) : Stage → Bool
  | .unchanged => false
  | .revise => decide (550 < j ∧ j < 750)
  | .paid => decide (900 ≤ j ∧ j < 1000)
  | .absent => decide (j = 1000)

def queryAward (s : Stage) :=
  (checkPrice e && mayTest J s,checkPrice e && mustTest J s)

theorem queryCorrect (all : span allCredits 1 601) (s : Stage) :
    ((queryAward e cash s).1 = true ↔ ∃ k, k ≤ 150 ∧ Proved k s) ∧
    ((queryAward e cash s).2 = true ↔ ∀ k, k ≤ 150 → Proved k s) := by
  have b : mayTest J s = true ↔ mayLaw J s := by cases s <;> simp [mayTest,mayLaw]
  have c : mustTest J s = true ↔ mustLaw J s := by cases s <;> simp [mustTest,mustLaw]
  simp only [queryAward,Bool.and_eq_true,check_iff,b,c,
    ← mayStage part objected intact yes seq e cash all s,
    ← mustStage part objected intact yes seq e cash all s]
  constructor
  · exact exists_congr fun n => and_congr_right fun ok =>
      (supported_iff _ _ _ _ _ _ _ _ all ok _).symm
  exact forall_congr' fun n => forall_congr' fun ok =>
    (supported_iff _ _ _ _ _ _ _ _ all ok _).symm

theorem uniqueAwardCase (all : span allCredits 1 601) (ok : k ≤ 150) :
    (∃ s, Proved k s ∧ ∀ t, Proved k t → t = s) ↔ priced e := by
  simp only [supported_iff _ _ _ _ _ _ _ _ all ok,← stageExact _ _ _ _ _ _ _ _ all ok,
    ← check_iff,decideAward]
  cases checkPrice e <;> simp

theorem examplesAward :
    decideAward decrease 400 150 = some .unchanged ∧
    decideAward decrease 400 149 = some .revise ∧
    decideAward decrease 500 50 = some .unchanged ∧
    decideAward decrease 550 0 = some .unchanged ∧
    queryAward decrease 551 .revise = (true,true) ∧
    queryAward decrease 750 .revise = (true,false) ∧
    queryAward decrease 750 .paid = (true,false) ∧
    queryAward decrease 900 .paid = (true,true) ∧
    queryAward decrease 1000 .absent = (true,true) ∧
    queryAward fractional 750 .paid = (false,false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookEarlySale
