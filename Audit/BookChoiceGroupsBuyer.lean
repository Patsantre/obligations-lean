import Audit.BookChoiceGroupsDecision
namespace Obligations.Audit.BookChoiceGroups
open BookRemedies ChoiceOfPerformance
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 3500000

def single : Menu := ⟨3,1,by decide,by decide⟩
def num : Goods → Nat
  | .reducePrice => 0
  | .repairFree => 1
  | .reimburseRepair => 2
  | .deliver => 3
def wrap (n : Notice Goods) : Notice Pick := ⟨n.actor,[num n.item],n.delivered⟩
def mapped (g : Option Goods) := g.map (fun x => [num x])

theorem faithful (n : Notice Goods) :
    (eligible (choices single .creditor) (encode single (wrap n)) ↔ eligible remedies n) ∧
    (eligible remedies n → codes single.count (wrap n).item = [num n.item]) := by
  rcases n with ⟨a,i,d⟩
  cases a <;> cases i <;> cases d <;> decide

theorem buyer (xs : BookRemedyRegister.Mail) :
    result single .creditor (xs.map wrap) = mapped (required .defective xs) := by
  change _ = mapped (first remedies xs)
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,head,first]
    by_cases h : eligible remedies n
    · rw [if_pos h,if_pos ((faithful n).1.mpr h),(faithful n).2 h]
      rfl
    rw [if_neg h,if_neg (mt (faithful n).1.mp h),ih]

theorem mappedInj (g h : Option Goods) : mapped g = mapped h ↔ g = h := by
  cases g with
  | none => cases h <;> simp [mapped]
  | some x =>
    cases h with
    | none => simp [mapped]
    | some y => cases x <;> cases y <;> decide

theorem buyer105 (xs : BookRemedyRegister.Mail) (part objected intact yes : Bool)
    (seq : Sequence) (delta : Int) (f : File) (g : Option Goods) (a : Account) :
    archive ⟨single,.creditor,xs.map wrap⟩ part objected intact yes seq delta f (mapped g) a ↔
    BookRemedyRegister.archive xs part objected intact yes seq delta f g a := by
  simp only [exact105,BookRemedyRegister.exact105,selected,buyer,mappedInj]

end Obligations.Audit.BookChoiceGroups
