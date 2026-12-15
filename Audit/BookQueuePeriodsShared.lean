import Audit.BookQueuePeriodsDates
namespace Obligations.Audit.BookQueuePeriods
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

def shared :=
  BookLivingRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
  ∃ out : Chart, ∀ w ∈ x :: xs, matchesRules w out

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    BookLivingRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
    ∀ w ∈ x :: xs, chart x = chart w := by
  apply and_congr_right
  intro _
  simp only [matchesExact]
  constructor
  · rintro ⟨y,h⟩ w u
    exact (h x (by simp)).symm.trans (h w u)
  exact fun h => ⟨chart x,h⟩

def check := BookLivingRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => test x w

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookLivingRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true]
  apply and_congr_right
  intro prior
  obtain ⟨_,b,y,all⟩ := prior
  have eq (w : Version) (u : w ∈ x :: xs) : b = BookLivingRegister.bank w.1 :=
    (BookFXRegister.reportExact ..).mp (all w.1 (List.mem_map.mpr ⟨w,u,rfl⟩)).1
  apply forall_congr'
  intro w
  apply forall_congr'
  intro u
  exact testExact x w ((eq x (by simp)).symm.trans (eq w u))

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookLivingRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  exact ⟨fun h => ⟨h.1.1,fun w u => ⟨h.1.2 w u,h.2 w u⟩⟩,
    fun h => ⟨⟨h.1,fun w u => (h.2 w u).1⟩,fun w u => (h.2 w u).2⟩⟩

end Obligations.Audit.BookQueuePeriods
