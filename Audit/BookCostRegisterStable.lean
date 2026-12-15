import Audit.BookCostRegisterDecision
import Audit.BookCostRegisterGaps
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

variable (missing : Item → PerformanceCosts.Source → Prop)
def robust :=
  ∀ v, extendsKnown x.2 missing v → ¬ BookTerms.collision v →
    shared part objected intact yes seq delta f g a m mail gs x [(x.1,v)] true prices

theorem gaps105 (empty : ∀ i s, missing i s → x.2 i s = none) :
    (shared part objected intact yes seq delta f g a m mail gs x [] true prices ∧
    robust part objected intact yes seq delta f g a m mail gs x prices missing) ↔
    shared part objected intact yes seq delta f g a m mail gs x [] true prices ∧
    ∀ i s, missing i s → ∃ t r, x.2 i t = some r := by
  apply and_congr_right
  intro single
  have u := (together105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp single
  have h := (resolution x.2 items covers (chosen x.2)).mpr
    ⟨(u.2 x (by simp)).1,rfl⟩
  refine Iff.trans ?_ ((stableExact x.2 missing empty (chosen x.2)).trans (and_iff_right h))
  have duplicate :
      BookPactRegister.shared part objected intact yes seq delta f g a m mail gs x.1 [x.1] true := by
    simpa only [BookPactRegister.shared,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,and_self,List.map_nil] using u.1
  simp only [robust,together105,List.map_cons,List.map_nil,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,duplicate,true_and,result,detailExact]
  constructor
  · intro all
    refine ⟨h,?_⟩
    intro v known good
    have l := (all v known good).2
    exact (resolution v items covers _).mpr l
  rintro ⟨_,all⟩ v known good
  exact ⟨(u.2 x (by simp)).1,(resolution v items covers _).mp (all v known good)⟩

end Obligations.Audit.BookCostRegister
