import Audit.BookThirdRegisterDates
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
local notation "Hist" => BookChronology.Lawsuits String String
local notation "F" => finish part objected intact yes seq
local notation "Output" => Full (Block.fields bundle String String (FinalValue F))

abbrev Case := BookReceiveRegister.Case × Version
variable (x : Case) (xs : List Case) (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)

def shared :=
  (∃ y z p ac costs notices parts receipts timeline, ∃ accounts : Nat → Code, satisfies gs p ∧ ∃ sheets : Hist → Output,
    BookPrioritySheet.writes x.1.1.1.1.1.1.1.1 ⟨m,p,mail⟩ part objected intact yes seq delta sheets ∧
    ∀ w ∈ x :: xs, ∀ ys, Reorder mail ys →
      supports w.1.1.1.1.1.1.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.1.1.1.1.1.1.2 f g a y z sheets ∧
      ∀ h, consistent w.1.1.1.1.1.1.1.1 ⟨m,p,ys⟩ part objected intact yes seq delta w.1.1.1.1.1.1.2 h (sheets h) ∧
        BookPactRegister.report true w.1.1.1.1.1.2 (BookPactRegister.allocated (Block.read bundle (sheets h))) ac ∧
        BookCostRegister.report detail prices w.1.1.1.1.2 (Block.read bundle (sheets h)) costs ∧
        BookActRegister.report limit w.1.1.1.2 (Block.read bundle (sheets h)) notices ∧
        BookPartRegister.report (BookPartRegister.basis w.1.1) w.1.1.2 (sheets h (.inl .credit)) (sheets h (.inr none)) parts ∧
        BookReceiveRegister.report w.1.2 (Block.read bundle (sheets h)) receipts ∧
        matched w.1.2 w.2 (Block.read bundle (sheets h)) timeline ∧
        ∀ d, assessed w.2 d (accounts d)) ∧
  ∃ r, ∀ w ∈ x :: xs, BookPrioritySheet.justified w.1.1.1.1.1.1.1 r

theorem together105 :
    shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit ↔
      BookReceiveRegister.shared part objected intact yes seq delta f g a m mail gs x.1 (xs.map Prod.fst) detail prices limit ∧
      ∀ w ∈ x :: xs, fits w.2 = true ∧ code x.2 = code w.2 := by
  constructor
  · rintro ⟨⟨y,z,p,bank,costs,notices,parts,rec,tl,ac,sat,s,ok,all⟩,r,why⟩
    refine ⟨⟨⟨y,z,p,bank,costs,notices,parts,rec,sat,s,ok,?_⟩,r,?_⟩,?_⟩
    · intro t mem ys perm
      change t ∈ (x :: xs).map Prod.fst at mem
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp mem
      obtain ⟨h,k⟩ := all w u ys perm
      exact ⟨h,fun i => ⟨(k i).1,(k i).2.1,(k i).2.2.1,(k i).2.2.2.1,(k i).2.2.2.2.1,(k i).2.2.2.2.2.1⟩⟩
    · intro t mem
      change t ∈ (x :: xs).map Prod.fst at mem
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp mem
      exact why w u
    have one (w : Case) (u : w ∈ x :: xs) : fits w.2 = true ∧ ac = (code w.2) := by
      obtain ⟨base,banks⟩ := all w u mail (.keep _)
      have row := checkedRows _ _ _ _ _ _ _ _ [] _ (base.2 []).1
      obtain ⟨prior,law,each⟩ := (banks []).2.2.2.2.2
      have okV := ((BookReceiveRegister.reportExact _ _ row.2.2.1 w.1.2 _).mp prior).1
      exact ⟨((matchedExact _ _ row.2.2.1 _ okV _ _).mp law).1,
        funext fun d => (assessedExact ..).mp (each d)⟩
    intro w u
    exact ⟨(one w u).1,((one x (by simp)).2.symm.trans (one w u).2)⟩
  rintro ⟨⟨⟨y,z,p,bank,costs,notices,parts,rec,sat,s,ok,all⟩,r,why⟩,each⟩
  have mem (w : Case) (u : w ∈ x :: xs) : w.1 ∈ x.1 :: xs.map Prod.fst :=
    List.mem_map.mpr ⟨w,u,rfl⟩
  refine ⟨⟨y,z,p,bank,costs,notices,parts,rec,(chain x.1.2 x.2.basis),(code x.2),sat,s,ok,?_⟩,r,fun w u => why w.1 (mem w u)⟩
  intro w u ys perm
  obtain ⟨base,bond⟩ := all w.1 (mem w u) ys perm
  refine ⟨base,?_⟩
  intro i
  have row := checkedRows _ _ _ _ _ _ _ _ i _ (base.2 i).1
  obtain ⟨first,second,third,fourth,fifth,prior⟩ := bond i
  have okV := (BookReceiveRegister.reportExact _ _ row.2.2.1 w.1.2 _).mp prior
  obtain ⟨base0,bond0⟩ := all x.1 (by simp) mail (.keep _)
  have row0 := checkedRows _ _ _ _ _ _ _ _ [] _ (base0.2 []).1
  have orig := (BookReceiveRegister.reportExact _ _ row0.2.2.1 x.1.2 _).mp (bond0 []).2.2.2.2.2
  have same := sameChain x.1.2 w.1.2 x.2 w.2 (orig.2.symm.trans okV.2) (each x (by simp)).1 (each w u).1
  exact ⟨first,second,third,fourth,fifth,prior,(matchedExact _ _ row.2.2.1 _ okV.1 _ _).mpr
    ⟨(each w u).1,same⟩,fun d => (assessedExact ..).mpr (congrFun (each w u).2 d)⟩

end Obligations.Audit.BookThirdRegister
