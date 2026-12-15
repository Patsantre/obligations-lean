import Audit.BookEarlyRegisterDates
namespace Obligations.Audit.BookEarlyRegister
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
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

def shared :=
  BookTermRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ dates : Nat → BookTermRegister.Entry, ∃ records : Nat → Entry,
    ∀ w ∈ x :: xs, ∀ d, BookTermRegister.answers w.1.1 w.1.2 d (dates d) ∧
      report w.2 d (dates d) (records d)

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookTermRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, result x = result w := by
  apply and_congr_right
  intro prior
  constructor
  · rintro ⟨dates,records,all⟩
    have unique (w : Case) (h : w ∈ x :: xs) : records = result w := by
      funext d
      obtain ⟨t,r⟩ := all w h d
      rw [reportExact,(BookTermRegister.answersExact ..).mp t] at r
      exact r
    exact fun w h => (unique x (by simp)).symm.trans (unique w h)
  intro all
  refine ⟨BookTermRegister.result x.1,result x,?_⟩
  intro w h d
  have rows := ((BookTermRegister.together105 ..).mp prior).2
  have e := (rows w.1 (List.mem_map.mpr ⟨w,h,rfl⟩)).2
  rw [e,all w h,BookTermRegister.answersExact,reportExact]
  exact ⟨rfl,rfl⟩

def check := BookTermRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => agree x w

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookTermRegister.decision105 part objected intact yes seq,together105]
  rw [List.all_eq_true]
  apply and_congr_right
  intro prior
  apply forall_congr'
  intro w
  apply forall_congr'
  intro h
  have rows := ((BookTermRegister.together105 ..).mp prior).2
  exact agreeExact x w (rows w.1 (List.mem_map.mpr ⟨w,h,rfl⟩)).2

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookTermRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  exact ⟨fun h => ⟨h.1.1,fun w u => ⟨h.1.2 w u,h.2 w u⟩⟩,
    fun h => ⟨⟨h.1,fun w u => (h.2 w u).1⟩,fun w u => (h.2 w u).2⟩⟩

end Obligations.Audit.BookEarlyRegister
