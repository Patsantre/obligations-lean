import Audit.BookActRegisterShared
namespace Obligations.Audit.BookActRegister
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
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : Horizon)

def check := BookCostRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices &&
    (x :: xs).all fun w => fits w.2 && decide (result limit x.2 = result limit w.2)

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookCostRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookCostRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩

def first (p q : Plan) : Option Nat :=
  if p = q then none else
  match p,q with
  | some (a,_),some (b,_) => some (min a b)
  | some (a,_),none | none,some (a,_) => some a
  | none,none => none

theorem boundary (p q : Plan) (d : Nat) :
    trim (some d) p = trim (some d) q ↔ ∀ t, first p q = some t → d < t := by
  by_cases eq : p = q
  · simp [eq,first]
  unfold first
  rw [if_neg eq]
  rcases p with _|⟨a,u⟩ <;> rcases q with _|⟨b,v⟩ <;> simp [trim] at eq ⊢
  all_goals try simp only [show ∀ i j : Nat, d < min i j ↔ d < i ∧ d < j by intro i j; rw [Nat.min_def]; split <;> omega]
  all_goals split <;> try split
  all_goals simp_all <;> try omega
  exact iff_of_false (fun k => eq k.1 k.2) (by omega)

theorem boundary105 (day : Nat) :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices (some day) ↔
      BookCostRegister.shared part objected intact yes seq delta f g a m mail gs x.1
        (xs.map Prod.fst) detail prices ∧
      ∀ w ∈ x :: xs, fits w.2 = true ∧ ∀ t, first (plan x.2) (plan w.2) = some t → day < t := by
  simp only [together105,result,boundary]

theorem future105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices none ↔
    ∀ d, shared part objected intact yes seq delta f g a m mail gs x xs detail prices (some d) := by
  simp only [together105,result]
  constructor
  · rintro ⟨k,u⟩ d
    exact ⟨k,fun w h => ⟨(u w h).1,congrArg (trim (some d)) (show plan x.2 = plan w.2 from (u w h).2)⟩⟩
  intro all
  refine ⟨(all 0).1,?_⟩
  intro w h
  refine ⟨((all 0).2 w h).1,(identify (plan x.2) (plan w.2)).mp ?_⟩
  intro d
  have eq := congrArg (fun p => atDay p d) (((all d).2 w h).2)
  simpa [trimmed,untilDay,Option.elim] using eq

end Obligations.Audit.BookActRegister
