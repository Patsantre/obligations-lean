import Audit.BookSiteRegisterReview
namespace Obligations.Audit.BookSiteRegister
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
  BookEarlyRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ r : Record, ∃ verdict : Review, ∀ w ∈ x :: xs, records w.2 r ∧ explains w verdict

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookEarlyRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, fits w.2 = true ∧ trace x.2 = trace w.2 := by
  apply and_congr_right
  intro prior
  simp only [recordsExact,explainsExact]
  constructor
  · rintro ⟨r,q,all⟩ w h
    obtain ⟨a,e⟩ := (all x (by simp)).1
    obtain ⟨b,f⟩ := (all w h).1
    exact ⟨b,(traceExact _ _ a b).mpr (e.symm.trans f)⟩
  intro all
  refine ⟨record x.2,result x,?_⟩
  intro w h
  obtain ⟨b,f⟩ := all w h
  have eq := (traceExact _ _ (all x (by simp)).1 b).mp f
  have rows := ((BookEarlyRegister.together105 ..).mp prior).2
  exact ⟨⟨b,eq⟩,sameResult _ _ eq (rows w.1 (List.mem_map.mpr ⟨w,h,rfl⟩))⟩

def check := BookEarlyRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits w.2 && decide (trace x.2 = trace w.2)

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookEarlyRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookEarlyRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩


end Obligations.Audit.BookSiteRegister
