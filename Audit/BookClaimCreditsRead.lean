import Audit.BookClaimCreditsEvents
namespace Obligations.Audit.BookClaimCreditsRead
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents

theorem zero (p : Portion) (lo : p.lo ≤ p.hi) : left p [] = p.hi-p.lo := by
  change p.hi-p.lo-p.covered [⟨0,0⟩] = _
  rw [covered_single _ _ lo]
  simp

theorem read (l : Ledger) (key : Key) (n start : Nat) (rs : List Row) (early : List Event)
    (found : l.findDuty key = .ok (duty key n start))
    (hist : snapshot l key (duty key n start) 20 rs)
    (st : stages (book (duty key n start) rs) early)
    (open11 : ∀ s : Side, s.reached (day 11) (day start) = true)
    (open12 : ∀ s : Side, s.reached (day 12) (day start) = true)
    (ext : Extent) (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ n)
    (range : (duty key n start).range ext = .ok p) :
    l.performanceCredits key ext (day 20) (day 20) =
      .ok (line 11 (p.hi-p.lo-left p early) ++
        line 12 (left p early-left p (ends (duty key n start) rs))) := by
  obtain ⟨reg,ok,a,b,c,d⟩ := st
  apply calendar l key _ _ _ _ (p.hi-p.lo) (left p early) (left p (ends (duty key n start) rs))
    found range hist reg
  have x := atTime key n start 11 .beforeEvent _ _ (open11 _) rfl (ok _ _) a p lo hi
  rw [zero p lo] at x
  exact ⟨x,atTime key n start 11 .atEvent _ _ (open11 _) rfl (ok _ _) b p lo hi,
    atTime key n start 12 .beforeEvent _ _ (open12 _) rfl (ok _ _) c p lo hi,
    atTime key n start 12 .atEvent _ _ (open12 _) rfl (ok _ _) d p lo hi⟩

variable (k z : Nat) (s : Timing) (law pact : Option Bool)

theorem portion (pos : 0 < k) (le : z ≤ 29*k) (ext : Extent) (p : Portion)
    (lo : p.lo ≤ p.hi) (hi : p.hi ≤ 290*k) (rng : (base k).range ext = .ok p) :
    (ledger k z s law pact).performanceCredits main ext (day 20) (day 20) =
      .ok (line 11 (p.hi-p.lo-window p z (30*k) (59*k-z)) ++
        line 12 (window p z (30*k) (59*k-z)-window p z (30*k) (290*k))) := by
  have h := (BookClaimHistoryRead.read k z s law pact pos le).1
  obtain ⟨a,b⟩ := original k z pos le p lo
  rw [← a,← b]
  exact read (ledger k z s law pact) main (290*k) 10 _ _ rfl h (mainStages k z pos le)
    (by intro t; cases t <;> rfl) (by intro t; cases t <;> rfl) ext p lo hi rng

theorem saleLines (pos : 0 < k) (le : z ≤ 29*k) :
    (ledger k z s law pact).performanceCredits price .whole (day 20) (day 20) =
      .ok [⟨day 11,10*k⟩,⟨day 12,90*k⟩] := by
  have h := (BookClaimHistoryRead.read k z s law pact pos le).2.1
  have eq := read (ledger k z s law pact) price (100*k) 7 _ _ rfl h (priceStages k pos)
    (by intro t; cases t <;> rfl) (by intro t; cases t <;> rfl) .whole ⟨0,100*k⟩
    (Nat.zero_le _) (Nat.le_refl _) (whole ..)
  obtain ⟨x,y⟩ := saleAmount k pos
  unfold sale at x
  rw [eq,x,y]
  have a : 100*k-90*k = 10*k := by omega
  have b : 0 < 10*k := by omega
  have c : 0 < 90*k := by omega
  simp [line,a,b,c]

end Obligations.Audit.BookClaimCreditsRead
