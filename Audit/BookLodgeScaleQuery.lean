import Audit.BookLodgeScaleSolve
namespace Obligations.Audit.BookLodgeScale
open PaymentAllocation BookImpute BookSeller
open ClaimTransfer.Warranty (Recovery)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open BookLodgeTrace Deposit BookLodging
open BookFill.ChargeTests (endDate)
open BookLodgeClaims
open PersonalLiquidationConsistency (Sequence)
open BookEarlySale (Edit junior priced decideAward)

variable (paid : Bool) (x : Claim) (part objected intact yes : Bool) (seq : Sequence)
variable (e : Edit) (cash k : Nat) (f : File) (p : Pair)
local notation "B" => amountsOf (net paid x)
local notation "J" => junior e cash
local notation "G" => solution paid x part objected intact yes seq e cash k f
local notation "I" => inspect paid x e cash k f

structure Target where
  category : CaseStage
  owed : Amounts
  denominator : Nat
  positive : 0 < denominator

def matchesAt (t : Target) (m : Nat) (s : CaseStage) (r : Result) :=
  s = t.category ∧ units t.denominator r.due = units m t.owed

theorem units_cancel (m : Nat) (pos : 0 < m) (a b : Amounts) :
    units m a = units m b ↔ a = b := by
  constructor
  · cases a; cases b
    simp only [units,Amounts.mk.injEq]
    exact fun h => ⟨Nat.eq_of_mul_eq_mul_left pos h.1,Nat.eq_of_mul_eq_mul_left pos h.2⟩
  exact congrArg _

theorem matches_convert (t : Target) (m : Nat) (pos : 0 < m) (n : Nat) (s : CaseStage) (r : Result) :
    matchesAt t (m*n) s (convert m r) ↔ matchesAt t n s r := by
  unfold matchesAt
  apply and_congr_right
  intro _
  simp only [convert,composeUnits,Nat.mul_comm t.denominator m]
  rw [← composeUnits,← composeUnits,units_cancel m pos]

variable (t : Target)
def test (a : Answer) (z : Target) :=
  decide (a.category = z.category ∧ units z.denominator a.result.due = units a.multiplier z.owed)

theorem match105 :
    (solve paid x e cash k f p).any (fun a => test a t) = true ↔
      ∃ m s r, G p m s r ∧ matchesAt t m s r := by
  constructor
  · cases eq : solve paid x e cash k f p with
    | none => simp [Option.any]
    | some a =>
      cases a with
      | mk d s r =>
        intro h
        exact ⟨d,s,r,((run105 paid x part objected intact yes seq e cash k f p d s r).mp eq).2,
          by unfold matchesAt; exact of_decide_eq_true h⟩
  rintro ⟨m,s,r,g,hit⟩
  obtain ⟨d,u,h,_,same⟩ := normalize105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g
  have pos := ((run105 paid x part objected intact yes seq e cash k f p d s u).mp h).2.1
  have refined := (matches_convert t d pos m s r).mpr hit
  rw [← same,Nat.mul_comm d m] at refined
  have a := (matches_convert t m g.1 d s u).mp refined
  rw [h]
  unfold matchesAt at a
  exact decide_eq_true a

abbrev Scenario := Nat × Pair

def query (cases : List Scenario) :=
  let accepts := fun w : Scenario => (solve paid x e cash w.1 f w.2).any (fun a => test a t)
  (cases.any accepts,!cases.isEmpty && cases.all accepts)

def attainable (w : Scenario) :=
  ∃ m s r, solution paid x part objected intact yes seq e cash w.1 f w.2 m s r ∧ matchesAt t m s r

theorem query105 (cases : List Scenario) :
    let q := query paid x e cash f t cases
    (q.1 = true ↔ ∃ w ∈ cases, attainable paid x part objected intact yes seq e cash f t w) ∧
    (q.2 = true ↔ cases ≠ [] ∧ ∀ w ∈ cases, attainable paid x part objected intact yes seq e cash f t w) := by
  have nonempty : (!cases.isEmpty) = true ↔ cases ≠ [] := by cases cases <;> simp [List.isEmpty]
  simp only [query,Bool.and_eq_true,nonempty,List.any_eq_true,List.all_eq_true,attainable,
    match105 paid x part objected intact yes seq]
  trivial

end Obligations.Audit.BookLodgeScale
