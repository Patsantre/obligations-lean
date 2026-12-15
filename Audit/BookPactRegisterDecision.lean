import Audit.BookPactRegisterShared
namespace Obligations.Audit.BookPactRegister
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
variable (x : Case) (xs : List Case) (detail : Bool)

def agreeWith (detail : Bool) (v w : Version) :=
  decide (totalsOf v = totalsOf w) && (!detail || same v w)

theorem compareExact (v w : Version) :
    agreeWith detail v w = true ↔ result detail v = result detail w := by
  cases detail <;> simp [agreeWith,result,sameExact]

def check := BookNamedBond.passes delta f g a m mail gs x.1 (xs.map Prod.fst) &&
    (x :: xs).all fun w => feasible w.2 && agreeWith detail x.2 w.2

theorem decision105 :
    check delta f g a m mail gs x xs detail = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail := by
  rw [check,Bool.and_eq_true,BookNamedBond.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,compareExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail := by
  simp only [together105]
  rw [BookNamedBond.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

theorem named105 :
    shared part objected intact yes seq delta f g a m mail gs x xs true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs false ∧
    ∀ w ∈ x :: xs, ∀ who, line x.2 who = line w.2 who := by
  simp only [together105,result,Prod.mk.injEq,if_true,Bool.false_eq_true,if_false,and_true]
  constructor
  · rintro ⟨h,all⟩
    exact ⟨⟨h,fun w u => ⟨(all w u).1,(all w u).2.1⟩⟩,fun w u => congrFun (all w u).2.2⟩
  rintro ⟨⟨h,all⟩,each⟩
  exact ⟨h,fun w u => ⟨(all w u).1,(all w u).2,funext (each w u)⟩⟩

end Obligations.Audit.BookPactRegister
