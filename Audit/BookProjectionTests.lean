import Audit.BookProjectionCase
namespace Obligations.Audit.BookProjection
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
variable {K : Type} {V : K → Type}

def legal (e : Example) :=
  (e.payment = true → e.paid ≤ e.first + e.second) ∧
  (e.filing = true → e.bound.lower ≤ e.bound.upper)

theorem valid (e : Example) (h : legal e) (r : Profile) :
    validAt reference (BookColumns.plan reference (exampleTable e)) point r := by
  rintro ⟨q,_⟩ on
  have a : (q = payment ∧ e.payment = true) ∨ (q = filing ∧ e.filing = true) := by
    change (match code q with | 1 => e.payment | 2 => e.filing | _ => false) = true at on
    unfold code at on
    split at on
    · exact .inl ⟨by rename_i eq; split at eq <;> first | contradiction | rfl,on⟩
    · exact .inr ⟨by rename_i eq; split at eq <;> first | contradiction | rfl,on⟩
    · contradiction
  rcases a with ⟨rfl,l⟩|⟨rfl,l⟩
  · constructor
    · exact ⟨rfl,h.1 l,trivial⟩
    · intro x y _ _ eq
      have same : x = y := eq
      rw [same]
  · constructor
    · exact h.2 l
    · intro x y _ _ eq
      have same : x = y := eq
      rw [same]

def unique (e : Example) := single (trial e) [true,false] (fun _ => false)

theorem trial_exact (e : Example) (h : legal e) :
    unique e = true ↔ ∃ o, common reference (BookColumns.book reference (exampleTable e))
      (assess point sarbash) o ∧ ∀ y, common reference (BookColumns.book reference (exampleTable e))
      (assess point sarbash) y → y = o := by
  have all (k : Bool) : k ∈ [true,false] := by cases k <;> simp
  apply single105 reference (exampleTable e) point sarbash _ [true,false]
    (compute_exact _ _ _ _ (facts e sarbash) (valid e h sarbash))
    (completeKeys _ all _) ⟨fun _ => 0⟩ _ all
  intro k
  constructor
  · intro h; contradiction
  intro s
  exact False.elim (Nat.zero_ne_one (s.elim 0 1))

def control (payment filing linked : Bool) (n : Nat) : Example :=
  ⟨5,6,7,⟨9,n,n,0⟩,payment,filing,linked⟩

theorem statuses :
    unique (control true true true 5) = true ∧
    (trial (control true true true 4)).isEmpty = true ∧
    unique (control true false true 4) = true ∧
    unique (control false true true 4) = false ∧
    unique (control false false false 4) = false := by
  decide

abbrev TestRow := Report Unit (fun _ => Option Nat)
def label (x : Option (Option Nat)) : TestRow := fun _ => x
theorem omission :
    fixedAt [label none] () = false ∧
    fixedAt [label (some none)] () = true ∧
    fixedAt [label (some none),label (some (some 0))] () = false ∧
    single ([label (some none),label (some none)]) [()] (fun _ => false) = true ∧
    single ([] : List TestRow) [()] (fun _ => false) = false := by decide

end Obligations.Audit.BookProjection
