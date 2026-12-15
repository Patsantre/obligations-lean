import Audit.BookElectionCourseShared
import Audit.BookElectionCourseLate
namespace Obligations.Audit.BookElectionCourse
open BookNamedBond (Scenario consistent)
open BookPrioritySheet BookChoiceGroups BookRemedies BookFill
open PersonalLiquidationConsistency (Sequence)
open PartialPerformanceConsistency
open BookFill.ChargeTests BookSuretyPayment ParagraphSources Paragraphs
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable (x : Version) (xs : List Version) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

def permits (y : Report) (i : Option Nat) (p : Picked) :=
  ∃ z, y.2.2 i = some z ∧ z p

theorem permitsExact (w : Version) (i : Option Nat) (p : Picked) :
    permits (report w) i p ↔ i ∈ dates w ∧ allows (w,i) p := by
  by_cases k : i ∈ dates w <;> simp [permits,report,selections,k,allowed]

theorem late105 (h : Sheet) (w : Version) (mem : w ∈ x :: xs)
    (i : Option Nat) (p : Picked) (ok : permits (report x) i p)
    (debtor : w.2.holder = .debtor) (late : w.2.course.due < p.1)
    (d : Nat) (seen : w.2.course.due < d) :
    (report x).2.1 .byDeadline d = .claimMain ∧
    ((report x).2.1 .lateAllowed d ≠ .claimMain ↔
      ∃ b, w.2.course.start = some b ∧ b ≤ d) := by
  rw [((together105 ..).mp h).2 w mem] at ok ⊢
  exact stillDue w i p debtor ((permitsExact ..).mp ok).2 late d seen

def batch (x : Version) := (dates x).map (fun i => (x,i))

def unanimous := shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ∧ ∃ p, ∀ w ∈ x :: xs, ∀ i ∈ dates w, allows (w,i) p

theorem agreement105 :
    (check delta f g a m mail gs x xs detail prices limit && compatible (batch x)) = true ↔
      unanimous part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [Bool.and_eq_true,decision105 part objected intact yes seq,compatibleExact,unanimous]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨p,all⟩
    refine ⟨p,?_⟩
    intro w u i m
    have e := ((together105 ..).mp h).2 w u
    have days : dates x = dates w := by
      obtain ⟨_,b,y,z⟩ := ((together105 ..).mp h).1.1
      have same (v : Version) (n : v ∈ x :: xs) : b = bank v :=
        (BookFXRegister.reportExact ..).mp (z v.1.1
          (List.mem_map.mpr ⟨v.1,List.mem_map.mpr ⟨v,n,rfl⟩,rfl⟩)).1
      rw [dates,dates,← same w u,← same x (by simp)]
    rw [← days] at m
    have yes := (permitsExact x i p).mpr ⟨m,all (x,i) (List.mem_map.mpr ⟨i,m,rfl⟩)⟩
    rw [e] at yes
    exact ((permitsExact ..).mp yes).2
  rintro ⟨p,k⟩
  refine ⟨p,?_⟩
  intro j u
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp u
  exact k x (by simp) i m

end Obligations.Audit.BookElectionCourse
