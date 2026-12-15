import Audit.BookOverlapUniform
import Audit.BookOriginTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
open Composition Identity
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def bounds17 (_ : Bool) : (0 : Int) ≤ 17 ∧ (17 : Int) ≤ 30 := by decide
local notation "DS" => familyAt (id : Bool → Bool) (fun _ => 17) bounds17
local notation "PS" => fun i => planOf ((DS) i)
local notation "All" => fun (_ _ : Bool) (_ : Topic) => True

theorem baseline17 : baseline DS All :=
  (baseline_iff _ _ ((facts_exact ..).mpr (fun _ _ _ => rfl))).mp
    ((all_answers ..).mpr (fun _ _ => rfl))

theorem all_filings :
    JointlyRealizable (simultaneous105 DS ChargeTests.samePayment (fun _ => True) All) := by
  apply (uniform_iff _ _ _ _ ⟨fun _ => [],trivial⟩ _).mpr baseline17
  rintro h _ ⟨i,k⟩ ⟨j,l⟩ link
  change k = l ∧ k ≠ .surviving ∧ k ≠ .untouched at link
  obtain ⟨rfl,a,b⟩ := link
  cases k <;> first | contradiction | (cases i <;> cases j <;> rfl)

theorem no_shared_remainder :
    ¬ JointlyRealizable (simultaneous105 DS sameRemainder (fun _ => True) All) := by
  intro valid
  have one := projects _ _ _ _ ⟨fun _ => [],trivial⟩ valid
  have ranges := ((across_exact _ _ _ _ ⟨fun _ => [],trivial⟩).mp one).2
  have bad : 500 ≤ 300 := ranges (fun _ => [later]) trivial (false,.surviving) (true,.surviving)
    (.direct (.inl (.inr ⟨rfl,rfl⟩)))
  omega

def includes300 (h : Bool → Lawsuits String String) :=
  ∀ i, (planOf ((DS) i)).low (h i) .surviving ≤ 300 ∧
    300 ≤ (planOf ((DS) i)).high (h i) .surviving

theorem pending_admitted : includes300 pendingPair ∧
    (planOf ((DS) false)).low (pendingPair false) .surviving = 250 ∧
    (planOf ((DS) true)).low (pendingPair true) .surviving = 300 := by
  refine ⟨?_,rfl,rfl⟩
  intro i
  cases i
  · change 250 ≤ 300 ∧ 300 ≤ 500
    decide
  change 300 ≤ 300 ∧ 300 ≤ 300
  decide

theorem common300 :
    JointlyRealizable (simultaneous105 DS sameRemainder includes300 All) := by
  apply (simultaneous_exact _ _ _ _ ⟨pendingPair,pending_admitted.1⟩).mpr
  refine ⟨(finite_iff ..).mp ((picks_iff ..).mp baseline17),?_⟩
  let value : Address (Point includes300) → Nat := fun x =>
    match x.2 with
    | .surviving => 300
    | k => (planOf ((DS) x.1.2)).low (x.1.1.val x.1.2) k
  apply (intervals_exact ..).mp
  refine ⟨value,?_,?_⟩
  · rintro ⟨⟨a,i⟩,k⟩
    cases k <;> first | exact a.property i | exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  rintro ⟨⟨a,i⟩,k⟩ ⟨⟨b,j⟩,l⟩ hit
  have link : sameRemainder (i,k) (j,l) :=
    hit.elim (fun h => h.2) (fun h => .inr ⟨h.1,h.2.1⟩)
  change (k = l ∧ k ≠ .surviving ∧ k ≠ .untouched) ∨ (k = .surviving ∧ l = .surviving) at link
  rcases link with ⟨rfl,u,v⟩ | ⟨rfl,rfl⟩
  · cases k <;> first | contradiction | (cases i <;> cases j <;> rfl)
  rfl

end Obligations.Audit.BookFill.ChargeTests
