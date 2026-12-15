import Audit.BookTermRegisterShared
namespace Obligations.Audit.BookTermRegister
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

def check := BookThirdRegister.check delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit &&
    (x :: xs).all fun w => fits w.2 && agree x w

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit = true ↔
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit := by
  rw [check,Bool.and_eq_true,BookThirdRegister.decision105 part objected intact yes seq,together105]
  simp only [List.all_eq_true,Bool.and_eq_true,agreeExact]

theorem pair105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ w ∈ xs, shared part objected intact yes seq delta f g a m mail gs x [w] detail prices limit := by
  simp only [together105]
  rw [BookThirdRegister.pair105]
  simp only [List.map_cons,List.map_nil,List.forall_mem_cons]
  simp
  constructor
  · rintro ⟨⟨base,rest⟩,u,all⟩
    exact ⟨⟨base,u⟩,fun w m => ⟨rest w m,u,all w m⟩⟩
  rintro ⟨⟨base,u⟩,all⟩
  exact ⟨⟨base,fun w m => (all w m).1⟩,u,fun w m => (all w m).2.2⟩


local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem crossing105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) (d : Nat) :
    advance w.1 w.2 false d ≠ advance w.1 w.2 true d ↔ 2 ≤ d ∧ split w.1 w.2 := by
  have ok := BookThirdRegister.inputs105 part objected intact yes seq delta f g a m mail gs
    x.1 (xs.map Prod.fst) detail prices limit ((together105 ..).mp h).1 w.1 (List.mem_map.mpr ⟨w,mem,rfl⟩)
  exact crossing _ _ ok.1 d

open PerformanceTerm
def changePeriod (p : Case) (a : Allowance) : Case := (p.1,{p.2 with period := a})

theorem periods105 :
    shared part objected intact yes seq delta f g a m mail gs (changePeriod x generalDemand)
      [changePeriod x loanDemand] detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit ∧
    ∀ d k, BookClock.observed x.2.demand d = some k →
      ∀ i, k + 7 ≤ i → i < k + 30 → i ∈ x.2.cal.closedDays := by
  simp only [together105,changePeriod,List.map_cons,List.map_nil,
    List.forall_mem_cons,fits]
  have eq : result (changePeriod x generalDemand) = result (changePeriod x loanDemand) ↔
      ∀ d k, BookClock.observed x.2.demand d = some k →
        ∀ i, k + 7 ≤ i → i < k + 30 → i ∈ x.2.cal.closedDays := by
    constructor
    · intro e d k h
      exact (sevenThirty x.2 d k h).mp (congrArg (fun z : Entry => z.2.2) (congrFun e d))
    intro all
    funext d
    have same : ask {x.2 with period := generalDemand} d = ask {x.2 with period := loanDemand} d := by
      cases h : BookClock.observed x.2.demand d with
      | none => simp [ask,demand,delay,h]
      | some k => exact (sevenThirty x.2 d k h).mpr (all d k h)
    exact congrArg (fun z => (outcome x.1 x.2 false d,outcome x.1 x.2 true d,z)) same
  unfold changePeriod at eq
  simp only [eq]
  have dup : BookThirdRegister.shared part objected intact yes seq delta f g a m mail gs x.1 [x.1] detail prices limit ↔
      BookThirdRegister.shared part objected intact yes seq delta f g a m mail gs x.1 [] detail prices limit := by
    simp [BookThirdRegister.shared]
  simp [dup,and_assoc]
  intro _ a b
  simp [a,b]

end Obligations.Audit.BookTermRegister

