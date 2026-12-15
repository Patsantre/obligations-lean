import Audit.RegistryIdentityReduction

namespace Obligations.Audit.IdentityCompact
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V)
  (a : Assessment H R)

abbrev Column (refs : I → Reference C E) := K ⊕ Slot refs
def Cell : Column (K := K) refs → Type
  | .inl k => V k
  | .inr s => Option (Answer refs d s)

abbrev Sheet := Outcome (Column (K := K) refs) (Cell refs d)

noncomputable def recordAt (i : I) (x : Answer refs d (index refs i)) :
    Report (Column (K := K) refs) (Cell refs d) := by
  letI := Classical.propDecidable
  exact fun
    | .inl k => d.write i x k
    | .inr s => if fixed (number refs s) then none else
        if eq : index refs i = s then some (some (eq ▸ x)) else none

def satisfies (i : I) (o : Sheet refs d) :=
  d.active i a = true → ∃ x,
    Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) x ∧
    extendsReport o (recordAt refs d i x)

def global (o : Sheet refs d) : Outcome K V := fun k => o (.inl k)

theorem split (i : I) (x : Answer refs d (index refs i)) (o : Sheet refs d) :
    extendsReport o (recordAt refs d i x) ↔
      extendsReport (global refs d o) (d.write i x) ∧
      (fixed (number refs (index refs i)) = false → o (.inr (index refs i)) = some x) := by
  constructor
  · intro h
    exact ⟨fun k v e => h (.inl k) v e,fun f =>
      h (.inr (index refs i)) (some x) (by simp [recordAt,f])⟩
  · rintro ⟨l,r⟩ (k|s) v e
    · exact l k v e
    · by_cases eq : index refs i = s
      · subst s
        cases f : fixed (number refs (index refs i)) with
        | true => simp [recordAt,f] at e
        | false =>
          have ev : some x = v := by simpa [recordAt,f] using e
          exact (r f).trans ev
      · simp [recordAt,eq] at e

theorem invariant (i : I) (on : d.active i a = true) (ok : validUse (row refs d i) a)
    (x y : Answer refs d (index refs i))
    (wx : Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) x)
    (wy : Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) y)
    (eq : same (number refs (index refs i)) (localAt refs d (index refs i)).model
      (inputs refs d a (index refs i)) x y) :
    recordAt refs d i x = recordAt refs d i y := by
  by_cases f : fixed (number refs (index refs i)) = true
  · funext k
    cases k with
    | inl k => exact congrFun ((ok on).2 x y wx wy eq) k
    | inr s =>
      by_cases e : index refs i = s
      · subst s; simp [recordAt,f]
      · simp [recordAt,e]
  · have h : restricted (number refs (index refs i)) = false := by
      simp [fixed] at f
      exact f.2
    have e : x = y := by simpa [same,h] using eq
    rw [e]

end Obligations.Audit.IdentityCompact
