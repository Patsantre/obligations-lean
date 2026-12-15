import Audit.BookClaimConcurrentTests
namespace Obligations.Audit.BookClaimSelection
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

def inner (n : Nat) (cs : List Portion) :=
  (cs.bind (fun q => [q.lo,q.hi])).filter (fun i => 0 < i && i < n)

theorem one (n : Nat) (cs : List Portion) (pos : 0 < n) (h : inner n cs = []) :
    (⟨0,n⟩ : Portion).pieces cs (fun _ => true) = [⟨0,n⟩] := by
  have ne := Nat.ne_of_gt pos
  unfold inner at h
  simp [Portion.pieces,h,List.eraseDups,List.eraseDups.loop,List.elem,(beq_eq_false_iff_ne _ _).mpr ne,ne,Ne.symm ne,pos,
    List.forIn_cons,List.forIn_nil,Nat.not_lt_zero]
  rfl

theorem two (n : Nat) (cs : List Portion) (lo : 0 < z) (hi : z < n) (h : inner n cs = [z]) :
    (⟨0,n⟩ : Portion).pieces cs (fun _ => true) = [⟨z,n⟩,⟨0,z⟩] := by
  have pos := Nat.lt_trans lo hi
  have ne := Nat.ne_of_gt pos
  have a := Nat.ne_of_gt lo
  have b := Nat.ne_of_lt hi
  unfold inner at h
  simp [Portion.pieces,h,List.eraseDups,List.eraseDups.loop,List.elem,(beq_eq_false_iff_ne _ _).mpr ne,ne,Ne.symm ne,pos,
    (beq_eq_false_iff_ne _ _).mpr a,(beq_eq_false_iff_ne _ _).mpr b,a,b,Ne.symm a,Ne.symm b,lo,hi,Nat.min_eq_right (Nat.le_of_lt hi),List.forIn_cons,List.forIn_nil,Nat.not_lt_zero]
  rfl

def cuts (c : Hist) :=
  (c.ends.filter (fun e => e.ref == c.schedule.ref && Side.atEvent.reached (day 20) e.when)).map (·.part) ++
    c.interruptions.map (·.part)
def passiveHist := book (base k) (first k z)
def activeHist := plain reverseKey k (basisDay s) 20 []
def region (n : Nat) : Portion := ⟨0,n⟩
def free := (⟨z,30*k⟩ : Portion)

theorem interior (pos : 0 < k) (le : z ≤ 29*k) :
    inner (30*k) (cuts (passiveHist k z)) = if 0 < z then [z] else [] := by
  have h : z < 30*k := by omega
  have a : ¬ 59*k-z < 30*k := by omega
  simp only [passiveHist,first,front]
  split <;> split <;> simp_all (config := {decide := true}) [inner,cuts,book,finish,entered,BookClaimHistoryRows.a,
    BookClaimHistoryRows.b,c,event,item,base,duty,Side.reached,List.bind]

theorem pieces (pos : 0 < k) (le : z ≤ 29*k) :
    (region (30*k)).pieces (cuts (passiveHist k z)) (fun _ => true) =
      if 0 < z then [free k z,region z] else [region (30*k)] := by
  have h := interior k z pos le
  split <;> rename_i e <;> simp only [e,if_true,if_false] at h
  · exact two z _ _ e (by omega) h
  · exact one _ _ (by omega) h

end Obligations.Audit.BookClaimSelection
