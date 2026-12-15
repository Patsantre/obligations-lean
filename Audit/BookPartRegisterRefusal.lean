import Audit.BookPartRegisterDecision
namespace Obligations.Audit.BookPartRegister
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

def objections (l : List Step) (s : Step) :=
  shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ∧
  ∀ w ∈ x :: xs, complaint (result (basis w) w.2) l s

theorem refusal105 (l : List Step) (s : Step) :
    objections part objected intact yes seq delta f g a m mail gs x xs detail prices limit l s ↔
      check delta f g a m mail gs x xs detail prices limit = true ∧ s.accepted = false ∧
      mode (basis x) x.2 = true ∧ partOf (500 - tendered l) s.amount = true ∧
      allows x.2.later (500 - tendered l) s.amount = true := by
  rw [objections,decision105 part objected intact yes seq]
  apply and_congr_right
  intro ok
  rw [← complaintExact]
  constructor
  · exact fun all => all x (by simp)
  intro h w mem
  rw [← (((together105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp ok).2 w mem).2]
  exact h

theorem replaceSources105 (y : Case)
    (same : x.1 = y.1) (split : x.2.split = y.2.split)
    (e : ∀ n k, n ≤ 500 → partOf n k = true → (allows x.2.later n k = true ↔ allows y.2.later n k = true)) :
    shared part objected intact yes seq delta f g a m mail gs x [y] detail prices limit ↔
    shared part objected intact yes seq delta f g a m mail gs x [] detail prices limit := by
  have basisEq : basis x = basis y := by unfold basis; rw [same]
  have fit : fits (basis x) x.2 = fits (basis y) y.2 := by unfold fits; rw [basisEq,split]
  have modeEq : mode (basis x) x.2 = mode (basis y) y.2 := by unfold mode; rw [basisEq,split]
  have outcomes : result (basis x) x.2 = result (basis y) y.2 := by
    unfold result
    rw [finiteExact,modeEq]
    have h := (coversExact 500 x.2.later y.2.later).mpr (fun i j l p => (e i j l p).mp)
    have k := (coversExact 500 y.2.later x.2.later).mpr (fun i j l p => (e i j l p).mpr)
    simp [matchesAll,h,k]
  simp only [together105,BookActRegister.shared,List.map_cons,List.map_nil,same,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,and_self,fit,outcomes]

end Obligations.Audit.BookPartRegister
