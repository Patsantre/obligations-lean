import Audit.BookTraceLoanAllocatedRange
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Allocated
open Versions.Catalog Identity
variable {I : Type} {J K : Type _} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (xs : J → Lawsuits String Party) (key : J → K) (u : J → Request)
  (p : J → Protected) (C : (I → Cash → Nat) → Prop)

def joint :=
  ∃ (ts : ∀ i, File (fs i) sarbash)
    (next : I ⊕ OpenFile Party sarbash → Origin.Source Party sarbash)
    (f : Question → Reply) (g : K → Question → Reply) (prior : K → J → Nat) (n : J → Nat),
    let a := addOpen (sources ts)
    let l := retainLocks (P := Party) (r := sarbash) (fun i => held i = true)
    let src := next ∘ Sum.inl
    sound f ∧ (∀ i, exactSource ts i (next i) ∧ retains a l i (next i)) ∧
    (∀ (M : Type) (use : M → I ⊕ OpenFile Party sarbash),
      settlement (a ∘ use) (l ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f ∧
        ∀ k, certifiedBy (next ∘ use) (g k)) ∧
    satisfiesCash src f C ∧
    (∀ k, sound (g k) ∧ (∀ q : Question, q.q ≠ paragraph .suit → g k q = f q) ∧
      six src (hearings atFile xs src) (g k) (prior k) C) ∧
    (∀ j, Witness SuretyConsistency.filingModel (u j) (n j) ∧
      g (key j) (issue (u j)) = decisionOf (n j) ∧
      (p j).confirmed ≤ n j ∧ n j ≤ (p j).confirmed + (p j).undecided)

theorem joint_exact (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j)) :
    joint fs held atFile xs key u p C ↔
      reconstructed fs held sarbash ∧ C (totals fs) ∧ compatibleClaims key u p := by
  constructor
  · rintro ⟨ts,next,f,g,prior,n,good,ok,all,money,_e,hit⟩
    let src := next ∘ Sum.inl
    have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
    have values : (fun i => amounts (src i).book) = totals fs :=
      funext fun i => totals_exact fs (ts i) (kept i)
    rw [← values]
    refine ⟨⟨ts,next,f,good,ok,fun M use => ⟨(all M use).1,(all M use).2.1⟩⟩,
      ((cash_exact ..).mp money).2,?_⟩
    intro i j eq same
    obtain ⟨wi,ai,li,_⟩ := hit i
    obtain ⟨wj,aj,_,hj⟩ := hit j
    rw [eq,same] at ai
    have num := decision_inj (ai.symm.trans aj)
    exact Nat.le_trans (Nat.max_le.mpr ⟨wi.1.1,li⟩)
      (Nat.le_trans (Nat.le_of_eq num) (Nat.le_min.mpr ⟨wj.1.2,hj⟩))
  rintro ⟨⟨ts,next,f,good,ok,all⟩,money,fit⟩
  let src := next ∘ Sum.inl
  have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
  have values : (fun i => amounts (src i).book) = totals fs :=
    funext fun i => totals_exact fs (ts i) (kept i)
  rw [← values] at money
  obtain ⟨pick,hit⟩ := choose_claims _ _ _ fit
  let prior := fun k j => award (pick k) (requestsAt src (hearings atFile xs src) j)
  refine ⟨ts,next,f,fun k => changeLaw (pick k) f,prior,fun j => award (pick (key j)) (u j),
    good,ok,?_,(cash_exact ..).mpr ⟨(all I Sum.inl).2,money⟩,?_,?_⟩
  · exact fun M use => ⟨(all M use).1,(all M use).2,fun k => reselect _ (pick k) f (all M use).2⟩
  · intro k
    refine ⟨changed_sound _ good,fun q h => ?_,(six_exact ..).mpr
      ⟨(cash_exact ..).mpr ⟨reselect _ (pick k) f (all I Sum.inl).2,money⟩,
        fun j => changed_issue _ _ _⟩⟩
    change changeLaw (pick k) f q = f q
    rw [changeLaw,dif_neg h]
  exact fun j => ⟨award_ok _ _ (valid j),changed_issue _ _ _,hit j⟩

end Allocated

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
