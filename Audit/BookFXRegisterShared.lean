import Audit.BookFXRegisterBank
namespace Obligations.Audit.BookFXRegister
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
abbrev Case := BookSiteRegister.Case × Version
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

def shared :=
  BookSiteRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ r : BookSiteRegister.Record, ∃ a : Entry, ∀ w ∈ x :: xs,
    BookSiteRegister.records w.1.2 r ∧ tied w.2 r ∧ report w.2 a

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookSiteRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, fits w.2 w.1.2 = true ∧ result x.2 = result w.2 := by
  apply and_congr_right
  intro prior
  have rows := ((BookSiteRegister.together105 ..).mp prior).2
  have each (w : Case) (h : w ∈ x :: xs) := rows w.1 (List.mem_map.mpr ⟨w,h,rfl⟩)
  simp only [BookSiteRegister.recordsExact,reportExact]
  constructor
  · rintro ⟨r,a,all⟩ w h
    obtain ⟨⟨ok,k⟩,u,e⟩ := all w h
    rw [k,tiedExact _ _ ok] at u
    exact ⟨u,(all x (by simp)).2.2.symm.trans e⟩
  intro all
  refine ⟨BookSiteRegister.record x.1.2,result x.2,?_⟩
  intro w h
  obtain ⟨ok,k⟩ := each w h
  have eq := (BookSiteRegister.traceExact _ _ (each x (by simp)).1 ok).mp k
  rw [eq,tiedExact _ _ ok]
  exact ⟨⟨ok,rfl⟩,all w h⟩

def check := BookSiteRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits w.2 w.1.2 && decide (result x.2 = result w.2)

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookSiteRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookSiteRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩


end Obligations.Audit.BookFXRegister
