import Audit.BookSharedMatrixTest
namespace Obligations.Audit.BookSharedMatrix
open PluralObligation BookMatrix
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
variable {n m' : Nat}
variable (x : Entry n m') (xs : List (Entry n m')) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

variable (i : Option Nat) (day : Nat)
variable (r : Vector n) (c : Vector m')
local notation "Prior" => BookElectionCourse.shared part objected intact yes seq delta f g a m mail gs
  x.branch (xs.map Entry.branch) detail prices limit
local notation "Pays" => ((x :: xs).map Entry.paid)
local notation "FactsIn" => ((x :: xs).map Entry.info)

def branch (left right : Regime) :=
  BookElectionCourse.shared part objected intact yes seq delta f g a m mail gs
    x.branch (xs.map Entry.branch) detail prices limit ∧
  (∀ w ∈ x :: xs, money w i day ∧ sumMembers n r = w.branch.2.amount) ∧
  supportsPair ((x :: xs).map Entry.info) left right

def qualify (left right : Regime) :=
  BookElectionCourse.check delta f g a m mail gs x.branch (xs.map Entry.branch) detail prices limit &&
    ((x :: xs).all fun w => checkMoney w i day && decide (sumMembers n r = w.branch.2.amount)) &&
    can ((x :: xs).map Entry.info) left right

theorem qualify105 (left right : Regime) :
    qualify delta f g a m mail gs x xs detail prices limit i day r left right = true ↔
    branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r left right := by
  simp only [qualify,branch,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    BookElectionCourse.decision105 part objected intact yes seq,moneyExact,canExact,and_assoc]

def shared :=
  branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .several .several ∧
  ∃ z, common r c ((x :: xs).map Entry.paid) z

def check :=
  qualify delta f g a m mail gs x xs detail prices limit i day r .several .several &&
    test r c ((x :: xs).map Entry.paid)

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r c

theorem decision105 :
    check delta f g a m mail gs x xs detail prices limit i day r c = true ↔ Sheet := by
  rw [check,Bool.and_eq_true,qualify105 part objected intact yes seq,testExact,shared]

theorem small105 :
    Sheet ↔
    branch part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r .several .several ∧
    ∀ qs, small Pays qs → ∃ z, common r c qs z := by
  rw [shared,smallExact]

theorem balance105 (h : Sheet) (w : Entry n m') (u : w ∈ x :: xs) (a' : Fin n) (b' : Fin m') (k : Nat) :
    (∃ z, common r c Pays z ∧ diff z w.paid a' b' = k) ↔
    peak Pays a' b' ≤ w.paid a' b' + k ∧
      allowed (freeRows r Pays) (freeCols c Pays) a' b' (w.paid a' b' + k - peak Pays a' b') :=
  leftAt _ _ _ ((existsExact ..).mp h.2) w.paid (List.mem_map.mpr ⟨w,u,rfl⟩) a' b' k

theorem witness105 (h : Sheet) (w : Entry n m') (u : w ∈ x :: xs) :
    money w i day ∧ sumMembers n r = w.branch.2.amount ∧
    extendsPaid r c w.paid (make r c Pays) ∧
    (determined r c Pays = true ↔ ∀ z, common r c Pays z → z = make r c Pays) := by
  have good := sound _ _ _ ((testExact ..).mpr h.2)
  have support := h.1.2.1 w u
  refine ⟨support.1,support.2,good.2 _ (List.mem_map.mpr ⟨w,u,rfl⟩),?_⟩
  rw [determinedExact]
  constructor
  · rintro ⟨z,_,v⟩ y t
    exact (v y t).trans (v _ good).symm
  exact fun all => ⟨_,good,all⟩

end Obligations.Audit.BookSharedMatrix
