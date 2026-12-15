import Audit.BookReceiveRegisterDecision
import Audit.BookReceiveRegisterDaily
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

theorem daily105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
      BookPartRegister.shared part objected intact yes seq delta f g a m mail gs x.1
        (xs.map Prod.fst) detail prices limit ∧
      ∀ w ∈ x :: xs, fits w.2 = true ∧ amount x.2.route.receipts = amount w.2.route.receipts ∧
        (disputed x.2 ↔ disputed w.2) ∧ controls x.2 = controls w.2 := by
  rw [together105]
  constructor
  · rintro ⟨base,each⟩
    exact ⟨base,fun w m => ⟨(each w m).1,(identify _ _ (each x (by simp)).1
      (each w m).1).mp (each w m).2⟩⟩
  rintro ⟨base,each⟩
  exact ⟨base,fun w m => ⟨(each w m).1,(identify _ _ (each x (by simp)).1
    (each w m).1).mpr (each w m).2⟩⟩

theorem histories105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
      BookPartRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit = true ∧
      ∀ w ∈ x :: xs, fits w.2 = true ∧ amount x.2.route.receipts = amount w.2.route.receipts ∧
        (disputed x.2 ↔ disputed w.2) ∧ controls x.2 = controls w.2 := by
  rw [decision105 false false false false .simultaneous,daily105,
    BookPartRegister.decision105 false false false false .simultaneous]

end Obligations.Audit.BookReceiveRegister
