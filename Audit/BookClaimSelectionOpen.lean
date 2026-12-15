import Audit.BookClaimSelection
namespace Obligations.Audit.BookClaimSelectionOpen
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

theorem before (pos : 0 < k) (le : z ≤ 29*k) (p : Portion)
    (ord : p.lo ≤ p.hi) (hi : p.hi ≤ 30*k) :
    ∃ v, (passiveHist k z).position p (day 20) (day 20) = .ok v ∧
      v.outstanding = p.hi-p.lo-(min p.hi z-p.lo) := by
  obtain ⟨ne,ok⟩ := (mainOk k z pos le).1
  obtain ⟨v,h,e⟩ := position main (290*k) 10 20 (paidOnly k z) rfl rfl ok ne p ord (by omega)
  refine ⟨v,h,?_⟩
  unfold paidOnly at e
  rw [e,(original k z pos le p ord).1]
  have u : min p.hi (290*k) ≤ max p.lo (30*k) := by omega
  simp [window,Nat.sub_eq_zero_of_le u]

theorem activeOpen (pos : 0 < k) :
    (activeHist k s).openParts (region k) (day 20) (day 20) = .ok [region k] := by
  obtain ⟨v,h,e⟩ := BookClaimHistoryCounter.empty k (basisDay s) (by cases s <;> rfl)
  change (activeHist k s).position (region k) (day 20) (day 20) = .ok v at h
  have pc := one k (cuts (activeHist k s)) pos rfl
  unfold cuts at pc
  unfold region at *
  simp only [Case.openParts,h,bind,Except.bind,pure,Except.pure,pc,Delay.liveSuffixes,
    Except.map,e,pos,if_true,Nat.sub_self]
  rfl

theorem passiveOpen (pos : 0 < k) (le : z ≤ 29*k) :
    (passiveHist k z).openParts (region (30*k)) (day 20) (day 20) = .ok [free k z] := by
  have pc := pieces k z pos le
  unfold cuts at pc
  obtain ⟨v,h,e⟩ := before k z pos le (region (30*k)) (Nat.zero_le _) (Nat.le_refl _)
  have inside : z < 30*k := by omega
  have bound := Nat.le_of_lt inside
  have nz : 0 < 30*k-z := by omega
  by_cases a : 0 < z
  · obtain ⟨u,b,c⟩ := before k z pos le (free k z) bound (Nat.le_refl _)
    obtain ⟨x,d,f⟩ := before k z pos le (region z) (Nat.zero_le _) bound
    have g : u.outstanding = 30*k-z := by simp [c,free,Nat.min_eq_right bound]
    have i : x.outstanding = 0 := by simp [f,region]
    simp only [Case.openParts,h,bind,Except.bind,pure,Except.pure,pc,a,if_true,Delay.liveSuffixes,
      b,d,Except.map,g,i,nz,Nat.lt_irrefl,if_false]
    change (Except.ok [⟨30*k-(30*k-z),30*k⟩] : Except (Damages.Issue String) (List Portion)) = _
    rw [Nat.sub_sub_self bound]
    rfl
  · have eq : z = 0 := by omega
    subst z
    have g : v.outstanding = 30*k := by simp [e,region]
    have p : 0 < 30*k := by omega
    simp only [Case.openParts,h,bind,Except.bind,pure,Except.pure,pc,a,if_false,Delay.liveSuffixes,
      Except.map,g,p,if_true]
    change (Except.ok [⟨30*k-30*k,30*k⟩] : Except (Damages.Issue String) (List Portion)) = _
    rw [Nat.sub_self]
    rfl

end Obligations.Audit.BookClaimSelectionOpen
