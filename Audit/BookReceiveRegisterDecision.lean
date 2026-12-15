import Audit.BookReceiveRegisterShared
namespace Obligations.Audit.BookReceiveRegister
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

def check := BookPartRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits w.2 && agrees x.2 w.2

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookPartRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,agreesExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookPartRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

open BookReceipt (total)
open ProperRecipient (Authority)
set_option quotPrecheck false
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit
local notation "OK" => check delta f g a m mail gs x xs detail prices limit

theorem complete105 :
    (Sheet ∧ ∀ w ∈ x :: xs, ∀ d, (entry w.2 d).common ≠ none) ↔
      OK = true ∧ x.2.route.authority ≠ .formerPower false .neitherKnewNorShouldHaveKnown := by
  rw [decision105 part objected intact yes seq]
  apply and_congr_right
  intro h
  have each := ((together105 ..).mp h).2
  rw [← noGap _ (each x (by simp)).1]
  constructor
  · exact fun all => all x (by simp)
  intro base w mem
  rw [← (each w mem).2]
  exact base

theorem eventual105 :
    (Sheet ∧ ∃ k, 3 ≤ k ∧ ∀ w ∈ x :: xs, ∀ d, k ≤ d → (entry w.2 d).common = some 1500) ↔
      OK = true ∧ total x.2.route.receipts = 1500 := by
  rw [decision105 part objected intact yes seq]
  apply and_congr_right
  intro h
  have each := ((together105 ..).mp h).2
  rw [← eventual _ (each x (by simp)).1]
  constructor
  · rintro ⟨k,le,all⟩
    exact ⟨k,le,all x (by simp)⟩
  rintro ⟨k,le,base⟩
  refine ⟨k,le,?_⟩
  intro w mem
  rw [← (each w mem).2]
  exact base

theorem actual105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) :
    w.2.route.cash = ⟨2,1500⟩ ∧ w.2.route.authority.bindsCreditor = false ∧
      BookReceipt.seen 3 w.2.route.receipts = 1000 :=
  (fitsExact _).mp ((((together105 ..).mp h).2 w mem).1)

end Obligations.Audit.BookReceiveRegister
