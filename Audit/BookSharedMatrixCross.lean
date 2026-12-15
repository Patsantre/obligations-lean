import Audit.BookSharedMatrixShared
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
open BookJointBasis (trade)
def splitTrade : Facts := ⟨some false,trade (some true),trade (some false)⟩

theorem restriction (qs : List Facts) (u : splitTrade ∈ qs) (l t : Regime) :
    supportsPair qs l t ↔ (∃ v, respectsAll qs v) ∧ l = .several ∧ t = .solidary := by
  have force (v : World) (h : respectsAll qs v) :
      (BookJointBasis.result v).1 = .several ∧ (BookJointBasis.result v).2 = .solidary :=
    (BookJointBasis.exception_scope ..).mp ⟨v,h _ u,rfl⟩
  constructor
  · rintro ⟨v,h,e⟩
    have pair := force v h
    rw [e] at pair
    exact ⟨⟨v,h⟩,pair⟩
  rintro ⟨⟨v,h⟩,rfl,rfl⟩
  exact ⟨v,h,Prod.ext (force v h).1 (force v h).2⟩

local notation "Sheet" => shared part objected intact yes seq delta f g a m mail gs x xs detail prices limit i day r c

theorem exception105 (u : splitTrade ∈ FactsIn) :
    ¬ Sheet ∧
    (∀ l t, qualify delta f g a m mail gs x xs detail prices limit i day r l t = true ↔
      Prior ∧ (∀ w ∈ x :: xs, money w i day ∧ sumMembers n r = w.branch.2.amount) ∧
      (∃ v, respectsAll FactsIn v) ∧ l = .several ∧ t = .solidary) := by
  constructor
  · intro h
    have bad := ((restriction _ u ..).mp h.1.2.2).2.2
    contradiction
  intro l t
  rw [qualify105 part objected intact yes seq,branch,restriction _ u]

theorem ordinary105 (h : Sheet) :
    ∃ v, respectsAll FactsIn v ∧ v.whole = false ∧
    (∀ y ∈ [v.debt,v.claim], y.statute = false ∧ y.clause = false ∧
      (y.business = true → y.exception = true)) ∧
    ∃ z, common r c Pays z := by
  obtain ⟨v,all,e⟩ := h.1.2.2
  have none (y : BookJointBasis.Side Bool) (k : (BookJointBasis.grounds v.whole y).regime = .several) :
      v.whole = false ∧ y.statute = false ∧ y.clause = false ∧
      (y.business = true → y.exception = true) := by
    have no : (BookJointBasis.grounds v.whole y).regime ≠ .solidary := by rw [k];decide
    rw [Ne,BookJointBasis.bases] at no
    simp at no
    exact no
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have debt := none v.debt a
  have claim := none v.claim b
  refine ⟨v,all,debt.1,?_,h.2⟩
  intro y m
  simp at m
  rcases m with rfl|rfl
  · exact debt.2
  exact claim.2

end Obligations.Audit.BookSharedMatrix
