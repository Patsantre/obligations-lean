import Audit.BookPropagationNat
namespace Obligations.Audit.BookPropagation
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H R K : Type} {V : K → Type}

namespace Filing
open BookFiling
variable (c : BookFiling.Case)

def joined (n : Nat) : Report Field (fun _ => Nat)
  | .credit => some (min c.payment.cash n)
  | .excess => some (c.payment.cash - n)
  | .filedAmount => some n
  | .remaining => some (n - c.payment.cash)

def records : Bool → List (Report Field (fun _ => Nat))
  | false => [allocation (split c)]
  | true => (VariantEnumeration.interval (low c) (high c)).map (joined c)

theorem at_sheet (o : Field → Nat) (r : Profile) :
    (∀ i, fits (records c) i o) ↔ possible c r o := by
  rw [range_exact]
  constructor
  · intro test
    obtain ⟨x,hx,paid⟩ := test false
    simp [records] at hx
    subst x
    obtain ⟨y,hy,bill⟩ := test true
    obtain ⟨n,hit,rfl⟩ := List.mem_map.mp hy
    obtain ⟨lo,hi⟩ := (VariantEnumeration.interval_iff ..).mp hit
    have credit : o .credit = credited c := paid .credit _ rfl
    have share : o .credit = min c.payment.cash n := bill .credit _ rfl
    refine ⟨n,⟨by omega,hi⟩,?_⟩
    funext k
    cases k
    · exact credit
    · exact paid .excess _ rfl
    · exact bill .filedAmount _ rfl
    exact bill .remaining _ rfl
  rintro ⟨n,⟨lo,hi⟩,rfl⟩ i
  cases i
  · refine ⟨_,.head _,?_⟩
    rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
  refine ⟨joined c n,List.mem_map.mpr ⟨n,(VariantEnumeration.interval_iff ..).mpr
    ⟨(Nat.max_le.mp lo).1,hi⟩,rfl⟩,?_⟩
  unfold high at hi
  unfold credited at lo
  intro k v h
  cases k <;> simp [joined] at h <;> subst v <;> simp [sheet,credited] <;> omega

def fields : List Field := [.credit,.excess,.filedAmount,.remaining]

def run := decideRows Tests.both fields (records c) (minimum Field).op

theorem correct (r : Profile) :
    run c = true ↔ works (BookFiling.refs c) (BookFiling.plan c) (fun b => b = input c) r := by
  rw [BookFiling.works_exact,run,decide_exact _ _ _ (by intro i; cases i <;> simp [Tests.both])
    (by intro k; cases k <;> simp [fields]) (minimum Field) (fun _ => 0)]
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨n,⟨lo,hi⟩,_⟩ := (range_exact c r o).mp ((at_sheet c o r).mp h)
    exact Nat.le_trans (Nat.max_le.mp lo).2 (Nat.le_trans hi (Nat.min_le_right ..))
  intro enough
  have le : credited c ≤ high c := Nat.le_min.mpr ⟨Nat.min_le_right ..,enough⟩
  exact ⟨_,(at_sheet c _ r).mpr (build c r (high c)
    ⟨Nat.max_le.mpr ⟨ordered c,le⟩,Nat.le_refl _⟩)⟩

theorem boundary : run (sample 5) = true ∧ run (sample 6) = false := by decide

end Filing
end Obligations.Audit.BookPropagation
