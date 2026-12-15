import Audit.BookClaimSelectionWrite
namespace Obligations.Audit.BookClaimSelectionNotice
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
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint
open BookClaimConcurrentPost
open Setoff (Chunk Match)
open BookClaimSelection
open BookClaimSelectionOpen
open Setoff (portionUnits availableAmount postChunks packJournal packAvailable Stage Working)
open BookClaimSelectionPack
open BookClaimSelectionStage
open BookClaimSelectionWrite
open Setoff (Notice)

def request : Notice String :=
  let n := (file k z s (some false) (some false)).notice
  {n with active := {n.active with extent := .part (region k)}, passive := {n.passive with extent := .part (region (30*k))},limit := some w}
abbrev l := ledger k z s (some false) (some false)
abbrev counter := duty reverseKey k (basisDay s)

theorem activeCalendar :
    (request k z w s).activeCalendar (counter k s) = .ok [⟨day 12,k⟩] := by
  cases s
  · rfl
  · exact BookClaimBookDates.calendar k z (some false) (some false)

def passiveCalendar (n : Nat) : Except (Damages.Issue String) (List Entry) := do
  if 0+n != n then throw .scope
  return [⟨day 11,n⟩]

theorem passiveDate (n : Nat) : passiveCalendar n = .ok [⟨day 11,n⟩] := by
  simp [passiveCalendar]
  rfl

theorem feed {A B E : Type} {x : Except E A} {v : A}
    (h : x = .ok v) (f : A → Except E B) : (x >>= f) = f v := by rw [h];rfl

abbrev Scan := List (Stage String)
abbrev Calc := Except (Damages.Issue String)
theorem runLast (f : Moment → Scan → Calc (ForInStep Scan)) (x : Stage String)
    (last : f (day 12) [] = .ok (.yield [x])) :
    (do let r ← forIn [day 12] [] f; pure r : Calc Scan) = .ok [x] := by
  simp only [List.forIn_cons,List.forIn_nil,last,bind,Except.bind,pure,Except.pure]

theorem runTwo (f : Moment → Scan → Calc (ForInStep Scan)) (x : Stage String)
    (skip : f (day 11) [] = .ok (.yield [])) (last : f (day 12) [] = .ok (.yield [x])) :
    (do let r ← forIn [day 11,day 12] [] f; pure r : Calc Scan) = .ok [x] := by
  simp only [List.forIn_cons,List.forIn_nil,skip,last,bind,Except.bind,pure,Except.pure]

theorem stages (pos : 0 < k) (nw : 0 < w) :
    (request k z w s).stages (l k z s) (day 20) buyer = .ok [stage k (request k z w s) (some true)] := by
  let n := request k z w s
  have del : n.delivered = some (day 20) := rfl
  have a : (l k z s).findDuty n.active.target = .ok (counter k s) := rfl
  have b : (l k z s).findDuty n.passive.target = .ok (base k) := rfl
  have x : (counter k s).range n.active.extent = .ok (region k) :=
    range _ _ _ _ _ (Nat.zero_le _) (Nat.le_refl _)
  have y : (base k).range n.passive.extent = .ok (region (30*k)) :=
    range _ _ _ _ _ (Nat.zero_le _) (by omega)
  have cap : (n.limit == some 0) = false := by
    change (some w == some 0) = false
    simp [Nat.ne_of_gt nw]
  change n.stages _ _ _ = _
  simp only [Notice.stages,del,cap,a,b,x,y,activeCalendar k z w s,okBind,doneBind]
  split
  · rename_i e
    exact Bool.noConfusion (show false = true from e)
  split
  · rename_i e
    cases s <;> exact Bool.noConfusion (show false = true from e)
  erw [feed (passiveDate (290*k))]
  have cond : (decide (0 < max 0 (min k (0+k))) &&
      decide (0 < max 0 (min (30*k) (0+290*k))) && !false) = true := by
    simp [pos,Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
  cases s
  · apply runLast
    split
    · rename_i e; exact Bool.noConfusion (show false = true from e)
    split
    · change (Except.ok (.yield [⟨n,some true,day 12,day 20,
          ⟨0,max 0 (min k (0+k))⟩,⟨0,max 0 (min (30*k) (0+290*k))⟩⟩]) : Calc (ForInStep Scan)) = _
      simp [Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
      rfl
    · rename_i e; exact False.elim (e cond)
  · apply runTwo
    · split
      · rfl
      split
      · rename_i e
        have no : (decide (0 < max 0 (min k 0)) &&
            decide (0 < max 0 (min (30*k) (0+290*k))) && !false) = false := by simp
        exact Bool.noConfusion (no.symm.trans e)
      · rfl
    split
    · rename_i e; exact Bool.noConfusion (show false = true from e)
    split
    · change (Except.ok (.yield [⟨n,some true,day 12,day 20,
          ⟨0,max 0 (min k (0+k))⟩,⟨0,max 0 (min (30*k) (0+290*k))⟩⟩]) : Calc (ForInStep Scan)) = _
      simp [Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
      rfl
    · rename_i e; exact False.elim (e cond)

end Obligations.Audit.BookClaimSelectionNotice
