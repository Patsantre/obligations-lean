import Audit.BookOrderCompactFiles
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]

variable (files : J → Dossier P B) (rule : Q → (J → Amounts) → Prop)
local notation "pool" => fun j => outcomes (files j)

theorem closed105 (localFailure : closedRule pool rule) :
    unified files rule ↔ ∀ qs : List Q, unified files (fun q f => q ∈ qs → rule q f) := by
  simp only [unified_exact]
  exact compact _ _ localFailure

variable (keys : Q → List J)

def localBooks (ids : List J) (qs : List Q) :=
  ∃ docs : J → List (Voucher P),
    (∀ j ∈ ids ++ scope keys qs, realizations (files j) (docs j)) ∧
    ∀ q ∈ qs, rule q (fun j => answer (docs j))

theorem local_exact (same : supported rule keys) (ids : List J) (qs : List Q) :
    localBooks files rule keys ids qs ↔ limited pool rule keys ids qs := by
  constructor
  · rintro ⟨docs,ok,h⟩
    exact ⟨_,fun j m => (outcomes_exact ..).mpr ⟨_,ok j m,rfl⟩,h⟩
  rintro ⟨f,p,h⟩
  let ls := ids ++ scope keys qs
  have pick (j : J) : ∃ vs, j ∈ ls → realizations (files j) vs ∧ answer vs = f j := by
    by_cases m : j ∈ ls
    · obtain ⟨v,k⟩ := (outcomes_exact ..).mp (p j m)
      exact ⟨v,fun _ => k⟩
    exact ⟨[],fun k => False.elim (m k)⟩
  let docs := fun j => Classical.choose (pick j)
  refine ⟨docs,fun j m => (Classical.choose_spec (pick j) m).1,?_⟩
  intro q k
  refine same q f _ ?_ (h q k)
  intro j n
  exact (Classical.choose_spec (pick j)
    (List.mem_append_of_mem_right _ (inScope keys qs q k j n))).2.symm

theorem global105 (same : supported rule keys) :
    unified files rule ↔ ∀ ids qs, localBooks files rule keys ids qs := by
  simp only [local_exact files rule keys same,unified_exact]
  exact finiteScope _ _ _ same

variable [DecidableEq J] (test : Q → (J → Amounts) → Bool)
local notation "pass" => (fun q f => test q f = true)

def inspect := run pool (fun _ _ _ => 0) keys test

theorem inspect105 (same : supported pass keys) (ids : List J) (qs : List Q) :
    inspect files keys test ids qs = true ↔ localBooks files pass keys ids qs := by
  rw [inspect,run_exact _ _ _ _ same,local_exact _ _ _ same]

theorem all105 (same : supported pass keys) :
    unified files pass ↔ ∀ ids qs, inspect files keys test ids qs = true := by
  simp only [inspect105 files keys test same,global105 files pass keys same]

end Obligations.Audit.FiniteConsistency
