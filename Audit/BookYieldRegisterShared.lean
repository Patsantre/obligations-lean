import Audit.BookYieldRegisterDates
namespace Obligations.Audit.BookYieldRegister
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
  BookFXRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ pricesAt : BookFXRegister.Entry, ∃ out : Summary,
    ∀ w ∈ x :: xs, BookFXRegister.report w.1.2 pricesAt ∧ supports w pricesAt out

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookFXRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, summary x = summary w := by
  apply and_congr_right
  intro prior
  simp only [BookFXRegister.reportExact]
  constructor
  · rintro ⟨s,o,all⟩
    have each (w : Case) (h : w ∈ x :: xs) : o = summary w := by
      obtain ⟨rfl,u⟩ := all w h
      exact (supportsExact w o).mp u
    exact fun w h => (each x (by simp)).symm.trans (each w h)
  intro all
  refine ⟨BookFXRegister.result x.1.2,summary x,?_⟩
  intro w h
  have rows := ((BookFXRegister.together105 ..).mp prior).2
  have eq := (rows w.1 (List.mem_map.mpr ⟨w,h,rfl⟩)).2
  rw [eq,supportsExact]
  exact ⟨rfl,all w h⟩

def check := BookFXRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => agree x w

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookFXRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,agreeExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookFXRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  exact ⟨fun h => ⟨h.1.1,fun w u => ⟨h.1.2 w u,h.2 w u⟩⟩,
    fun h => ⟨⟨h.1,fun w u => (h.2 w u).1⟩,fun w u => (h.2 w u).2⟩⟩

end Obligations.Audit.BookYieldRegister
