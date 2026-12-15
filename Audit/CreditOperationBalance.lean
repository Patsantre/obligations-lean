import Audit.CreditOperationParts

namespace Obligations.Audit.CreditOperationBalance
open Discharge CreditOperations CreditOperationParts PaymentCreditParts
open CoverageMultiplicity JournalDelta BatchCounterCredit BatchCounterBands
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]

structure Breakdown where
  recorded : Nat
  unlinked : Nat
  credited : Nat
  offset : Nat
  other : Nat
  repeated : Nat
  deriving DecidableEq, Repr

def Breakdown.unused (r : Breakdown) := r.offset + r.other + r.repeated

def Breakdown.balance (r : Breakdown) :=
  r.recorded + r.unlinked = r.credited + r.unused

def Breakdown.residual (r : Breakdown) : Option Nat :=
  if r.unlinked = 0 then some (r.recorded - r.credited) else none

theorem residual_iff (r : Breakdown) (ok : r.balance) (n : Nat) :
    r.residual = some n ↔ r.unlinked = 0 ∧ n = r.unused := by
  unfold Breakdown.balance at ok
  by_cases h : r.unlinked = 0
  · simp [Breakdown.residual,h]; omega
  simp [Breakdown.residual,h]

theorem complete_iff (n : Nat) (xs ys : List Portion) :
    BookGrowth.added n xs ys = 0 ↔
      ∀ u, u < n → hit ys u = true → hit xs u = true := by
  change tally n (fun u => hit ys u && !hit xs u) = 0 ↔ _
  rw [tallyZero]
  constructor
  · intro test u lt yes
    have e := test u lt
    cases h : hit xs u <;> simp [h,yes] at e ⊢
  intro test u lt
  cases h : hit ys u with
  | false => rfl
  | true => rw [test u lt h]; rfl

variable (b : Book String P) (k : Target String P) (t : Moment) (vs : List (Posting P))

def amounts (d : Duty String P) (c : Delay.Case String P) (rows : List Delay.Entry) : Breakdown :=
  let n := c.schedule.units
  let ps := parts b k t d
  let payments := paid c t t
  let posted := slices k vs
  ⟨CreditOperationParts.sum ps,BookGrowth.added n ps payments,PaymentCreditTotal.total t rows,
    priorOverlap n posted payments,elsewhere n (rest c t t) posted payments,excess n ps⟩

def assess : Except (Damages.Issue String) Breakdown := do
  let d ← b.findDuty k
  let c ← b.history k t t
  let rows ← b.performanceCredits k .whole t t
  return amounts b k t vs d c rows

theorem exact (valid : law b t vs) (r : Breakdown)
    (run : assess b k t vs = .ok r) :
    separate (operations b k t) ∧
    ∃ d c, b.findDuty k = .ok d ∧ b.history k t t = .ok c ∧
      (∀ x, x ∈ operations b k t ↔ x ∈ directRows b k t) ∧
      (r.unlinked = 0 ↔ ∀ u, u < c.schedule.units → hit (paid c t t) u = true →
        hit (parts b k t d) u = true) ∧
      (ConfirmedCoverage.Plain d.case t → d.case.schedule.opens ≠ t → r.balance) := by
  unfold assess at run
  obtain ⟨d,found,h⟩ := (LedgerInsert.seq ..).mp run
  obtain ⟨c,read,y⟩ := (LedgerInsert.seq ..).mp h
  obtain ⟨rows,credits,final⟩ := (LedgerInsert.seq ..).mp y
  cases final
  refine ⟨once _,d,c,found,read,retains _ (consistent b k t d c found read),
    complete_iff ..,fun plain start => ?_⟩
  have account := (valid k d c rows found read plain start credits).2
  have size := CreditOperationParts.difference b k t d c found read
  simp only [Breakdown.balance,Breakdown.unused,amounts]
  dsimp only at size
  omega

end Obligations.Audit.CreditOperationBalance
