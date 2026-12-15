import Audit.BookIdentityConflict
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open Composition Identity

private theorem inner_eq {α : Type _} {β : α → Type _} {i j : α} {x : β i} {y : β j}
    (h : (⟨i,x⟩ : Sigma β) = ⟨j,y⟩) : HEq x y := by
  cases h
  rfl

private theorem eq_raw (f g : Identity.Case String String sarbash)
    (y : (planOf f).Result) (z : (planOf g).Result) (q : Paragraphs.Paragraph)
    (h : reply f y q = reply g z q) : HEq (y.2 (q,())) (z.2 (q,())) := by
  dsimp only [reply] at h
  have he := inner_eq h
  have e := eq_of_heq he
  have result := inner_eq e
  exact result

local notation "Base" => unified casePair (links casePair) (consistentFacts casePair)

def allQueries :=
  { Base with possible := fun a y => (Base).possible a y ∧
      (∀ i j q, query (casePair i) (a.history i) q = query (casePair j) (a.history j) q →
        reply (casePair i) (y i) q = reply (casePair j) (y j) q) }

theorem equality_boundary :
    JointlyRealizable Base ∧ ¬ JointlyRealizable allQueries := by
  refine ⟨unified_joint casePair,?_⟩
  intro test
  obtain ⟨y,⟨⟨ok,_⟩,same⟩,sat⟩ := test pendingAssessment ⟨rfl,pair_scope _⟩
  have w : Witness (Portfolio.combined (fun i => planOf (casePair i)) (links casePair)
      (consistentFacts casePair)) pendingAssessment y := ⟨ok,sat⟩
  have localW := ((Portfolio.witness_iff ..).mp w).2
  obtain ⟨a,b⟩ := same_bank_inputs (pendingPair false) (pendingPair true)
  exact bank_conflict _ _ _ _ (localW false) (localW true)
    ⟨eq_of_heq (eq_raw _ _ _ _ _ (same false true bank20 a)),
     eq_of_heq (eq_raw _ _ _ _ _ (same false true bank22 b))⟩

end Obligations.Audit.BookFill.ChargeTests
