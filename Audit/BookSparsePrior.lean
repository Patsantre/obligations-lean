import Audit.BookSparseCheck
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Prior
variable (es : I → Episode T) (hold : Request → Bool) (prev : Selection)

def ask (i : I) := (es i).s.filing
def floorAt (i : I) := if hold (ask es i) then award prev (ask es i) else low es i
def ceilingAt (i : I) := if hold (ask es i) then award prev (ask es i) else high es i
def feasible := balances es ∧ overlaps (edge es) (floorAt es hold prev) (ceilingAt es hold prev)

theorem bounds (i : I) (n : Nat) :
    (floorAt es hold prev i ≤ n ∧ n ≤ ceilingAt es hold prev i) ↔
    (minimum (ask es i) ≤ n ∧ n ≤ maximum (ask es i)) ∧
    (hold (ask es i) = true → n = award prev (ask es i)) := by
  have b : minimum (ask es i) ≤ award prev (ask es i) ∧
      award prev (ask es i) ≤ maximum (ask es i) := (award_ok prev _ (es i).suit).1
  cases h : hold (ask es i) with
  | false => simp [floorAt,ceilingAt,h]; rfl
  | true =>
    simp only [floorAt,ceilingAt,h,if_true,true_implies]
    omega

def outside (u : Request) := hold u = true ∨ ∀ i, ask es i ≠ u

theorem select (ok : feasible es hold prev) :
    ∃ selectedPrior : Selection, (∀ u, outside es hold u → selectedPrior u = prev u) ∧
      ∀ i j, edge es i j → award selectedPrior (ask es i) = award selectedPrior (ask es j) := by
  obtain ⟨n,b,same⟩ := (intervals_exact ..).mpr ok.2
  have spec (i) := (bounds es hold prev i (n i)).mp (b i)
  letI := Classical.propDecidable
  let selectedPrior : Selection := fun u => if h : outside es hold u then prev u else
    n (Classical.choose (show ∃ i, ask es i = u from by
      apply Classical.byContradiction
      intro miss
      exact h (.inr (fun i e => miss ⟨i,e⟩))))
  have keep (u) (h : outside es hold u) : selectedPrior u = prev u := dif_pos h
  have hit (i) : award selectedPrior (ask es i) = n i := by
    by_cases h : outside es hold (ask es i)
    · have eq := keep _ h
      rw [show award selectedPrior (ask es i) = award prev (ask es i) by simp only [award,eq]]
      exact ((spec i).2 (h.resolve_right (fun a => a i rfl))).symm
    have eq : selectedPrior (ask es i) = n i := by
      refine (dif_neg h).trans ?_
      exact same _ i (.inr (Classical.choose_spec (show ∃ j, ask es j = ask es i from ⟨i,rfl⟩)))
    rw [award,eq,Nat.max_eq_right (spec i).1.1,Nat.min_eq_right (spec i).1.2]
  exact ⟨selectedPrior,keep,fun i j e => by rw [hit,hit,same i j e]⟩
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
