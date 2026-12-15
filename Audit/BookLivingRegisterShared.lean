import Audit.BookLivingRegisterDecision
namespace Obligations.Audit.BookLivingRegister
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
  BookYieldRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ pricesAt : BookFXRegister.Entry, ∃ out : View,
    ∀ w ∈ x :: xs, BookFXRegister.report w.1.1.2 pricesAt ∧ writes w pricesAt out

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookYieldRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, result x = result w := by
  apply and_congr_right
  intro prior
  simp only [BookFXRegister.reportExact]
  have banks := ((BookFXRegister.together105 ..).mp ((BookYieldRegister.together105 ..).mp prior).1).2
  have eq (w : Case) (u : w ∈ x :: xs) : bank x = bank w :=
    (banks w.1.1 (List.mem_map.mpr ⟨w.1,List.mem_map.mpr ⟨w,u,rfl⟩,rfl⟩)).2
  constructor
  · rintro ⟨s,o,all⟩
    have each (w : Case) (h : w ∈ x :: xs) : o = result w := by
      obtain ⟨rfl,u⟩ := all w h
      exact (writesExact w o).mp u
    exact fun w h => (each x (by simp)).symm.trans (each w h)
  intro all
  refine ⟨bank x,result x,?_⟩
  intro w h
  change bank x = bank w ∧ writes w (bank x) (result x)
  rw [eq w h,writesExact]
  exact ⟨rfl,all w h⟩

def check := BookYieldRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => agree x w

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookYieldRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true]
  apply and_congr_right
  intro prior
  have banks := ((BookFXRegister.together105 ..).mp ((BookYieldRegister.together105 ..).mp prior).1).2
  have eq (w : Case) (u : w ∈ x :: xs) : bank x = bank w :=
    (banks w.1.1 (List.mem_map.mpr ⟨w.1,List.mem_map.mpr ⟨w,u,rfl⟩,rfl⟩)).2
  apply forall_congr'
  intro w
  apply forall_congr'
  intro u
  exact agreeExact x w (eq w u)

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookYieldRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  exact ⟨fun h => ⟨h.1.1,fun w u => ⟨h.1.2 w u,h.2 w u⟩⟩,
    fun h => ⟨⟨h.1,fun w u => (h.2 w u).1⟩,fun w u => (h.2 w u).2⟩⟩

end Obligations.Audit.BookLivingRegister
