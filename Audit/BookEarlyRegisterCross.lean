import Audit.BookEarlyRegisterOnset
namespace Obligations.Audit.BookEarlyRegister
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


open BookTermRegister (received advance start)
open PerformanceTerm
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit

theorem contrast105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs)
    (dispute : BookReceiveRegister.disputed w.1.1.1.2)
    (size : w.1.2.advance ≤ 1500) (b : Bool) (d : Nat) (later : 2 < d) :
    denied b (result x d).2.1 = some false ∧
    (denied b (result x d).1 = some true ↔
      (w.1.2.advance ≤ received w.1.1 false d ∧
        ∀ i, i < d → received w.1.1 false i < w.1.2.advance) ∧
        w.1.2.allowance ≠ .immediate ∧ (mode w.2 b).permits = false) ∧
    (flagged b (result x d).1 = some true ↔
      w.2.accepted = false ∧ w.2.safe = true ∧ denied b (result x d).1 = some true) := by
  obtain ⟨prev,all⟩ := (together105 ..).mp h
  have prior := ((BookTermRegister.together105 ..).mp prev).1
  have ok := BookThirdRegister.inputs105 part objected intact yes seq delta f g a m mail gs _ _ detail prices limit prior w.1.1
    (List.mem_map.mpr ⟨w.1,List.mem_map.mpr ⟨w,mem,rfl⟩,rfl⟩)
  unfold BookReceiveRegister.disputed at dispute
  have paid : w.1.2.advance ≤ received w.1.1 true 2 := by
    change w.1.2.advance ≤ (BookReceiveRegister.entry w.1.1.1.2 2).liberal
    rw [(BookReceiveRegister.amounts _ ok.1 _).2,if_pos dispute,if_pos (Nat.le_refl 2)]
    exact size
  rw [all w mem]
  exact ⟨cannotRepeat _ _ _ _ _ _ _ later paid,
    (onset w.1.1 w.1.2 w.2 false b d).trans (and_congr (firstReached ..) Iff.rfl),
    flaggedExact w.2 b d (advance w.1.1 w.1.2 false d)⟩

def conflict (o : Both) := ∃ a b, o = some (a,b) ∧ a ≠ b

theorem regime105 (h : Sheet) (w : Case) (mem : w ∈ x :: xs) (d : Nat) :
    conflict (result x d).2.2 ↔
      (∃ r, BookTermRegister.demand w.1.2 d = .determined r ∧ d < r.first) ∧
      w.2.parties.actor ≠ w.2.parties.other ∧
        w.2.grounds.restriction.isSome = w.2.grounds.permission.isSome := by
  rw [((together105 ..).mp h).2 w mem]
  change conflict (readAt w.2 d (BookTermRegister.demand w.1.2 d)) ↔ _
  cases BookTermRegister.demand w.1.2 d <;> simp [conflict,readAt,regime,and_assoc]

end Obligations.Audit.BookEarlyRegister
