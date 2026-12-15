import Audit.BookCostRegisterShared
namespace Obligations.Audit.BookCostRegister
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
variable (x : Case) (xs : List Case) (detail : Bool) (prices : Prices)

def check := BookPactRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) true &&
    (x :: xs).all fun w => clean w.2 items && decide (result detail prices x.2 = result detail prices w.2)

theorem decision105 :
    check delta f g a m mail gs x xs detail prices = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices := by
  rw [check,Bool.and_eq_true,BookPactRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices := by
  simp only [together105]
  rw [BookPactRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

theorem future105 :
    shared part objected intact yes seq delta f g a m mail gs x xs true prices ↔
    ∀ p, shared part objected intact yes seq delta f g a m mail gs x xs false p := by
  simp only [together105,result,detailExact]
  constructor
  · rintro ⟨k,u⟩ p
    exact ⟨k,fun w h => ⟨(u w h).1,(identify _ _).mpr (u w h).2 p⟩⟩
  intro all
  exact ⟨(all prices).1,fun w h => ⟨((all prices).2 w h).1,
    (identify _ _).mp (fun p => ((all p).2 w h).2)⟩⟩

end Obligations.Audit.BookCostRegister
