import Audit.BookTraceGlobalGap
import Obligations.SuretyDeadline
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


open Identity Surety.Deadline
variable {J : Type _} {K : Type _} (key : J → K) (u : J → Request) (p : J → Protected)

def floorAt (a : Request) (b : Protected) := max (minimum a) b.confirmed
def ceilingAt (a : Request) (b : Protected) := min (maximum a) (b.confirmed + b.undecided)

def compatibleClaims :=
  ∀ i j, key i = key j → u i = u j → floorAt (u i) (p i) ≤ ceilingAt (u j) (p j)

def coversClaims (pick : K → Selection) :=
  ∀ j, (p j).confirmed ≤ award (pick (key j)) (u j) ∧
    award (pick (key j)) (u j) ≤ (p j).confirmed + (p j).undecided

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) : ∃ m, P m ∧ ∀ l, P l → m ≤ l := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases small : ∃ l, l < n ∧ P l
    · obtain ⟨l,lt,ok⟩ := small
      exact ih l lt ok
    exact ⟨n,h,fun l hl => Nat.le_of_not_lt (fun lt => small ⟨l,lt,hl⟩)⟩

theorem choose_claims (h : compatibleClaims key u p) :
    ∃ pick, coversClaims key u p pick := by
  let bound (k : K) (a : Request) (n : Nat) :=
    ∃ j, key j = k ∧ u j = a ∧ ceilingAt (u j) (p j) = n
  have found (k : K) (a : Request) :
      ∃ n, ∀ i, key i = k → u i = a → floorAt (u i) (p i) ≤ n ∧ n ≤ ceilingAt (u i) (p i) := by
    by_cases hit : ∃ n, bound k a n
    · obtain ⟨n,ok⟩ := hit
      obtain ⟨m,⟨j,e,b,rfl⟩,minimal⟩ := least _ n ok
      exact ⟨_,fun i f g => ⟨h i j (f.trans e.symm) (g.trans b.symm),minimal _ ⟨i,f,g,rfl⟩⟩⟩
    exact ⟨0,fun i f g => (hit ⟨_,i,f,g,rfl⟩).elim⟩
  let pick := fun k a => (found k a).choose
  refine ⟨pick,?_⟩
  intro i
  have limits : floorAt (u i) (p i) ≤ pick (key i) (u i) ∧
      pick (key i) (u i) ≤ ceilingAt (u i) (p i) := (found _ _).choose_spec i rfl rfl
  unfold floorAt ceilingAt at limits
  unfold award
  omega

theorem claims_exact (valid : ∀ i, SuretyConsistency.filingModel.admissible (u i)) :
    (∃ pick, coversClaims key u p pick) ↔ compatibleClaims key u p := by
  refine ⟨?_,choose_claims key u p⟩
  rintro ⟨pick,ok⟩ i j e a
  have l := ok i
  have r := ok j
  have b : minimum (u i) ≤ award (pick (key i)) (u i) ∧ award (pick (key i)) (u i) ≤ maximum (u i) :=
    (award_ok _ _ (valid i)).1
  rw [e,a] at l b
  rw [a]
  unfold floorAt ceilingAt
  omega

end OriginTrace
end Obligations.Audit.BookFill.Intake
