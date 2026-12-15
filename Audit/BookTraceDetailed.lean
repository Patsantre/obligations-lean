import Audit.BookTraceIntersections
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


open Versions.Catalog Surety.Deadline Identity
variable {I : Type} {J K : Type _} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (xs : J → Lawsuits String Party) (key : J → K) (p : J → Protected)
  (C : (I → Cash → Nat) → Prop)

def detailed :=
  ∃ (ts : ∀ i, File (fs i) sarbash)
    (next : I ⊕ OpenFile Party sarbash → Origin.Source Party sarbash)
    (f : Question → Reply) (g : K → Question → Reply) (n : K → J → Nat),
    let a := addOpen (sources ts)
    let l := retainLocks (P := Party) (r := sarbash) (fun i => held i = true)
    let src := next ∘ Sum.inl
    sound f ∧ (∀ i, exactSource ts i (next i) ∧ retains a l i (next i)) ∧
    (∀ (M : Type) (use : M → I ⊕ OpenFile Party sarbash),
      settlement (a ∘ use) (l ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f ∧
        ∀ k, certifiedBy (next ∘ use) (g k)) ∧
    satisfiesCash src f C ∧
    (∀ k, sound (g k) ∧ (∀ q : Question, q.q ≠ paragraph .suit → g k q = f q) ∧
      six src (hearings atFile xs src) (g k) (n k) C) ∧
    (∀ j, (p j).confirmed ≤ n (key j) j ∧ n (key j) j ≤ (p j).confirmed + (p j).undecided)

theorem detailed_exact :
    detailed fs held atFile xs key p C ↔
      reconstructed fs held sarbash ∧ C (totals fs) ∧
      compatibleClaims key (requestList fs atFile xs) p := by
  constructor
  · rintro ⟨ts,next,f,g,n,good,ok,all,money,e,hit⟩
    let src := next ∘ Sum.inl
    have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
    have values : (fun i => amounts (src i).book) = totals fs :=
      funext fun i => totals_exact fs (ts i) (kept i)
    rw [← requests_exact fs atFile xs ts src kept,← values]
    refine ⟨⟨ts,next,f,good,ok,fun M use => ⟨(all M use).1,(all M use).2.1⟩⟩,
      ((cash_exact ..).mp money).2,?_⟩
    have fit k := must_fit _ _ (admissibleAt src (hearings atFile xs src)) (e k).1
      ((six_exact ..).mp (e k).2.2).2
    intro i j eq same
    have common := (fit (key i)).2 i j same
    have a := (fit (key i)).1 i
    have b := (fit (key j)).1 j
    have c := hit i
    have d := hit j
    rw [eq] at common a c
    exact Nat.le_trans (Nat.max_le.mpr ⟨a.1,c.1⟩) (Nat.le_trans (Nat.le_of_eq common) (Nat.le_min.mpr ⟨b.2,d.2⟩))
  rintro ⟨⟨ts,next,f,good,ok,all⟩,money,fit⟩
  let src := next ∘ Sum.inl
  have kept (i) : Preserved (ts i).start (src i) := (ok (.inl i)).2.1
  have values : (fun i => amounts (src i).book) = totals fs :=
    funext fun i => totals_exact fs (ts i) (kept i)
  rw [← values] at money
  rw [← requests_exact fs atFile xs ts src kept] at fit
  obtain ⟨pick,hit⟩ := choose_claims _ _ _ fit
  let n := fun k j => award (pick k) (requestsAt src (hearings atFile xs src) j)
  refine ⟨ts,next,f,fun k => changeLaw (pick k) f,n,good,ok,?_,
    (cash_exact ..).mpr ⟨(all I Sum.inl).2,money⟩,?_,hit⟩
  · exact fun M use => ⟨(all M use).1,(all M use).2,fun k => reselect _ (pick k) f (all M use).2⟩
  intro k
  refine ⟨changed_sound _ good,fun q h => ?_,(six_exact ..).mpr
    ⟨(cash_exact ..).mpr ⟨reselect _ (pick k) f (all I Sum.inl).2,money⟩,
      fun j => changed_issue _ _ _⟩⟩
  change changeLaw (pick k) f q = f q
  rw [changeLaw,dif_neg h]

end OriginTrace
end Obligations.Audit.BookFill.Intake
