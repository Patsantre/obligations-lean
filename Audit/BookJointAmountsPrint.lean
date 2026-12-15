import Audit.BookJointAmountsMany
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}
open BookFill.Identity BookReadings BookChronology SuretyConsistency
variable {Id P : Type} [DecidableEq Id] [DecidableEq P] {profile : Profile}
  (d : Case Id P profile)
local notation "History" => Lawsuits Id P

def bounds (h : History) := (docket d.out d.cut d.day d.amount h).history

theorem printed (m : History → Nat) :
    BookGround.printed d (byDocket d) m ↔
    (∀ h, m h ∈ values (bounds d h)) ∧ ∀ h g, bounds d h = bounds d g → m h = m g := by
  rw [BookGround.printed_exact]
  simp only [values_exact]
  constructor
  · rintro ⟨ok,same⟩
    exact ⟨ok,fun h g eq => same h g (.inl (congrArg some eq))⟩
  rintro ⟨ok,same⟩
  refine ⟨ok,fun h g link => same h g ?_⟩
  rcases link with e|e
  · exact Option.some.inj e
  exact congrArg Consistency.Assessment.history e

theorem lower (h : History) :
    min (bounds d h).collectible (bounds d h).lower ∈ values (bounds d h) := by
  rw [values_exact]
  have ok : (bounds d h).lower ≤ (bounds d h).upper :=
    (summary_ok d.out d.cut d.day h).2
  omega

noncomputable def factor (m : History → Nat) (x : FilingBounds) : Nat :=
  @dite Nat (∃ g, bounds d g = x) (Classical.propDecidable _) (fun h => m h.choose) (fun _ => 0)

theorem recover (m : History → Nat) (ok : BookGround.printed d (byDocket d) m)
    (h : History) : factor d m (bounds d h) = m h := by
  have yes : ∃ g, bounds d g = bounds d h := ⟨h,rfl⟩
  simp only [factor,dif_pos yes]
  exact ((printed d m).mp ok).2 _ _ yes.choose_spec

def fill (n : FilingBounds → Nat) (x : FilingBounds) :=
  if n x ∈ values x then n x else min x.collectible x.lower

theorem complete (n : FilingBounds → Nat) :
    BookGround.printed d (byDocket d) (fun h => fill n (bounds d h)) := by
  apply (printed ..).mpr
  constructor
  · intro h
    unfold fill
    split
    · assumption
    exact lower d h
  exact fun _ _ e => congrArg (fill n) e

end Obligations.Audit.BookJointAmounts
