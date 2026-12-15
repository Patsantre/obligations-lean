import Audit.BookSparsePriorCheck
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

def worstLower (i : I) := if hold (ask es i) then high es i else low es i
def worstUpper (i : I) := if hold (ask es i) then low es i else high es i

def independent :=
  balances es ∧ ∀ i j, Joined (edge es) i j → ask es i ≠ ask es j →
    worstLower es hold i ≤ worstUpper es hold j

theorem extremes (i : I) :
    floorAt es hold prev i ≤ worstLower es hold i ∧
    worstUpper es hold i ≤ ceilingAt es hold prev i ∧
    floorAt es hold prev i ≤ ceilingAt es hold prev i := by
  have b : low es i ≤ award prev (ask es i) ∧ award prev (ask es i) ≤ high es i :=
    (award_ok prev _ (es i).suit).1
  cases h : hold (ask es i) <;>
    simp [floorAt,ceilingAt,worstLower,worstUpper,h,b.1,b.2,Nat.le_trans b.1 b.2]

theorem robust : (∀ p, feasible es hold p) ↔ independent es hold := by
  constructor
  · intro all
    refine ⟨(all minimum).1,?_⟩
    intro i j path ne
    letI := Classical.typeDecidableEq Request
    let p : Selection := fun u => if u = ask es i then maximum u else minimum u
    have left : floorAt es hold p i = worstLower es hold i := by
      have b : minimum (ask es i) ≤ maximum (ask es i) :=
        Nat.le_trans (award_ok minimum _ (es i).suit).1.1 (award_ok minimum _ (es i).suit).1.2
      simp only [floorAt,worstLower,award,p,if_true,Nat.max_eq_right b,Nat.min_self]
      rfl
    have right : ceilingAt es hold p j = worstUpper es hold j := by
      have b : minimum (ask es j) ≤ maximum (ask es j) :=
        Nat.le_trans (award_ok minimum _ (es j).suit).1.1 (award_ok minimum _ (es j).suit).1.2
      simp only [ceilingAt,worstUpper,award,p,if_neg (Ne.symm ne),Nat.max_self,Nat.min_eq_right b]
      rfl
    rw [← left,← right]
    exact (all p).2 i j path
  intro ok p
  refine ⟨ok.1,?_⟩
  intro i j path
  by_cases e : ask es i = ask es j
  · have eq : floorAt es hold p i = floorAt es hold p j := by
      change (if hold (ask es i) then award p (ask es i) else minimum (ask es i)) = _
      rw [e]
      rfl
    rw [eq]
    exact (extremes es hold p j).2.2
  exact Nat.le_trans (extremes es hold p i).1
    (Nat.le_trans (ok.2 i j path e) (extremes es hold p j).2.1)
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
