import Audit.RegistryIdentityLedger

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}

local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)

theorem catalog : ParagraphReview.paragraphs.all (fun p =>
    decide (fixed (leader p) = fixed p ∧ (fixed p = false → leader p = p))) = true := rfl

theorem classification (p : Paragraph) :
    fixed (leader p) = fixed p ∧ (fixed p = false → leader p = p) :=
  of_decide_eq_true (List.all_eq_true.mp catalog p (ParagraphReview.covers p))

theorem aliases (p q : Paragraph) (same : leader p = leader q) (ne : p ≠ q) :
    fixed p = true ∧ fixed q = true := by
  have eq := (classification p).1.symm.trans ((congrArg fixed same).trans (classification q).1)
  cases f : fixed p with
  | true => exact ⟨rfl,eq.symm.trans f⟩
  | false =>
    exact False.elim (ne (((classification p).2 f).symm.trans
      (same.trans ((classification q).2 (eq.symm.trans f)))))

variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)

theorem alternatives (i : I) (h : fixed (row refs d i).number = false) (j : I) :
    index refs i = index refs j ↔
      (refs i).number = (refs j).number ∧
      (refs i).claim = (refs j).claim ∧ (refs i).event = (refs j).event ∧
      (refs i).cut = (refs j).cut ∧ (refs i).known = (refs j).known := by
  rw [same_iff]
  apply and_congr_left
  intro _
  constructor
  · intro eq
    apply Classical.byContradiction
    intro ne
    have yes := (classification (refs i).number).1.trans (aliases _ _ eq ne).1
    exact Bool.noConfusion (h.symm.trans yes)
  exact congrArg leader

def reference (p : Paragraph) : Reference Unit Unit := ⟨p,(),(),⟨1,0⟩,⟨1,0⟩⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem allSources : (groups reference ParagraphReview.paragraphs).length = 82 := rfl

end Obligations.Audit.RegistryIdentity
