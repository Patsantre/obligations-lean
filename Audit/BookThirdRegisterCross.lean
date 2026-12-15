import Audit.BookThirdRegisterDecision
namespace Obligations.Audit.BookThirdRegister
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

open BookPayer
open BookPartRegister (evaluate mode basis rule)
def required (w : Case) (n k : Nat) :=
  let b := basis w.1.1
  let v := w.1.1.2
  requiredForPart (offer w.2.proposal) w.2.proposal.neighbour v.split
    (rule (appliesPart b) v.later) ⟨n,k⟩

def finding (w : Case) (n k : Nat) :=
  evaluate (mode (basis w.1.1) w.1.1.2) w.1.1.2.later n k false

theorem requiredExact (w : Case) (n k : Nat) :
    required w n k ↔ (grounds w.2.proposal).required = true ∧ finding w n k = .must := by
  rw [(correct w.2.proposal).1]
  unfold required requiredForPart finding mode
  dsimp only
  apply and_congr_right
  intro _
  rw [eq_comm,← BookPartRegister.evaluateExact]
  rfl

theorem part105 (h : shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit)
    (w : Case) (mem : w ∈ x :: xs) (n k : Nat) (le : n ≤ 500) :
    required w n k ↔ required x n k := by
  obtain ⟨r,c⟩ := (together105 ..).mp h
  have t := ((BookReceiveRegister.together105 ..).mp r).1
  have u := ((BookPartRegister.together105 ..).mp t).2
  have mem1 : w.1 ∈ x.1 :: xs.map Prod.fst := List.mem_map.mpr ⟨w,mem,rfl⟩
  have mem2 : w.1.1 ∈ x.1.1 :: (xs.map Prod.fst).map Prod.fst := List.mem_map.mpr ⟨w.1,mem1,rfl⟩
  have e := (u w.1.1 mem2).2
  unfold BookPartRegister.result at e
  rw [BookPartRegister.finiteExact,BookPartRegister.matchesExact] at e
  have eq : finding x n k = finding w n k := e n le k false
  have gr : grounds x.2.proposal = grounds w.2.proposal :=
    congrArg Prod.fst (congrFun (c w mem).2 0)
  rw [requiredExact,requiredExact,eq,gr]

theorem alternatives105 (h : shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit)
    (w : Case) (mem : w ∈ x :: xs) (d : Nat) :
    differs w.2 d ↔ extra x.2.proposal = true ∧
      (ready x.2.setoff d ∨ (x.2.deposit.ground ≠ .none ∧
      (bill x.2.proposal x.2.basis).payableFrom ≤ x.2.deposit.lodged.day ∧
      x.2.deposit.outcome.creditVisible d = true)) := by
  have ev : events x.2 d = events w.2 d :=
    congrArg (fun c : Code => c.2.2) (congrFun (((together105 ..).mp h).2 w mem).2 d)
  rw [← differsExact]
  unfold differs
  rw [ev]

end Obligations.Audit.BookThirdRegister
