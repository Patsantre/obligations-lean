import Audit.BookTriggerCutsDeposit
namespace Obligations.Audit.BookTriggerCuts
open PerformanceTerm ConditionalPerformance UnilateralExercise
open BookLodgeTrace BookLodging Deposit BookCreditorCuts
open SolidaryCreditors BookPriorityClaim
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
variable (f : BookRemedies.File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants)
variable {n : Nat} (x : BookSharedMatrix.Entry 1 n) (xs : List (BookSharedMatrix.Entry 1 n))
variable (detail : Bool) (prices : BookCostRegister.Prices) (limit : BookActRegister.Horizon)
variable (i : Option Nat) (day : Nat) (r : Vector 1) (t : SolidaryCreditors.Terms n)
variable (pool : List (SolidaryCreditors.Demand n)) (primary priority : BookCreditorCuts.Log n)
variable (j : Fin n) (file : BookLodgeTrace.File)

variable {P A : Type} {contract : Agreement P A}
variable (extra : List Trigger) (os : BookTriggerCuts.Log contract)

def shared :=
  BookDepositCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file ∧
  ∃ fs, agrees (track file (sumMembers 1 r) extra) fs os

def check :=
  BookDepositCuts.check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file &&
    test (track file (sumMembers 1 r) extra) os

local notation "Prior" => BookDepositCuts.shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file
local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra
local notation "Run" => check delta f g a m mail gs x xs detail prices limit i day r t pool primary priority j file extra
local notation "Facts" => track file (sumMembers 1 r) extra

theorem decision105 : Run os = true ↔ Sheet os := by
  rw [check,Bool.and_eq_true,BookDepositCuts.decision105 part objected intact yes seq,testExact,shared]

theorem pairs105 : Sheet os ↔ Prior ∧ ∀ u ∈ os, ∀ v ∈ os, Sheet [u,v] := by
  simp only [shared,← testExact]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun u m v l => ⟨h,(pairExact ..).mp k u m v l⟩⟩
  rintro ⟨h,k⟩
  exact ⟨h,(pairExact ..).mpr fun u m v l => (k u m v l).2⟩

theorem forced105 (h : Sheet os) (c : BookTriggerCuts.Claim contract) :
    (∀ fs, agrees Facts fs os → succeeds c Facts fs) ↔
      succeeds c Facts (minimum Facts os) :=
  forced _ _ ((testExact ..).mpr h.2) c

theorem split105 (c : BookTriggerCuts.Claim contract) :
    (Run (.exercise c true :: os) && Run (.exercise c false :: os)) = true ↔
      Prior ∧ ∃ fs gs, agrees Facts fs os ∧ agrees Facts gs os ∧
        succeeds c Facts fs ∧ ¬ succeeds c Facts gs := by
  rw [check,check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    BookDepositCuts.decision105 part objected intact yes seq,← splitExact,Bool.and_eq_true]
  exact ⟨fun ⟨⟨h,v⟩,_,u⟩ => ⟨h,v,u⟩,fun ⟨h,v,u⟩ => ⟨⟨h,v⟩,h,u⟩⟩

theorem gap105 (h : Sheet os) (c : BookTriggerCuts.Claim contract)
    (mem : Observation.exercise {c with strict := false} true ∈ os) :
    ∃ fs, agrees Facts fs os ∧
      (¬ succeeds {c with strict := true} Facts fs ↔
        ((BookDepositCuts.amount file (BookTriggerCuts.day c) = sumMembers 1 r ∧
          file.lodged ≤ BookTriggerCuts.day c ∧ file.lodged ≤ c.last) ∨
          BookTrigger.byDate extra (BookTriggerCuts.day c) c.last) ∨
        ¬ BookTrigger.covers fs (BookTriggerCuts.day c) c.last) := by
  obtain ⟨fs,k⟩ := h.2
  refine ⟨fs,k,?_⟩
  have ok := (show succeeds {c with strict := false} Facts fs ↔ true = true from k _ mem).mpr rfl
  rw [strictGap _ c fs ok,counted]

theorem recover105 (h : Sheet os) (full : file.principal = sumMembers 1 r)
    (onlyDeposit : extra = []) (last k : Nat) (timely : file.lodged ≤ last) :
    ∀ fs, agrees Facts fs os →
      (BookDepositCuts.first (fun now => file.lodged ≤ now ∧
        BookTrigger.result (Facts now) fs now last ≠ .failed) k ↔ (k,Event.refundDebtor) ∈ file.events) := by
  obtain ⟨_,_,_,pos,_,_,q,u,_⟩ := h.1
  intro fs _
  rw [onlyDeposit,← full]
  exact identified file last q u pos timely fs k

end Obligations.Audit.BookTriggerCuts
