import Audit.BookFillOffset
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (x : Option Nat) (comparison : Nat)
variable (o : Full (fields Id Party (resultKind V)))

def resultAt : BookSanctions.Result := o (.inr (some (.inr (some none))))

theorem offset_fit :
    fits (offsetItem q x comparison V) terms xs q.reading o ↔
      awards o true = x ∧ ∃ pair, compared q x comparison pair ∧ resultAt o = conclude q x pair := by
  constructor
  · rintro ⟨pair,w,h⟩
    exact ⟨h (.inr (some (.inl true))) _ rfl,pair,w,h (.inr (some (.inr (some none)))) _ rfl⟩
  rintro ⟨a,pair,w,e⟩
  refine ⟨pair,w,?_⟩
  rintro (k | (_ | ((_ | _) | (_ | (_ | j))))) v hit
  all_goals first | exact Eq.trans a (Option.some.inj hit) | exact Eq.trans e (Option.some.inj hit) | cases hit

def accepted (z : BookSanctions.Result) :=
  Witness (BookSanctions.model q) (BookSanctions.atDate q) z ∧ z.choice = x

theorem exact_offset (ok : BookSanctions.valid q) :
    (BookSanctions.allowed q (awards o true) ∧ fits (offsetItem q x comparison V) terms xs q.reading o) ↔
    awards o true = x ∧ accepted q x (resultAt o) := by
  rw [offset_fit]
  constructor
  · rintro ⟨a,e,pair,w,h⟩
    rw [e] at a
    rw [h]
    exact ⟨e,primary q x comparison ok a w,rfl⟩
  rintro ⟨e,w,g⟩
  have a := (BookSanctions.extend q ok x).mp ⟨_,w,g⟩
  obtain ⟨pair,v⟩ := OffsetDamagesConsistency.offset_realizable _
    (BookSanctions.offset_valid q ok (x.getD comparison))
  rw [e]
  exact ⟨a,rfl,pair,v,BookSanctions.unique q w (primary q x comparison ok a v) g⟩

def output (z : BookSanctions.Result) (tail : (k : X) → V k) : (j : Option X) → resultKind V j
  | none => z
  | some k => tail k

noncomputable def withOffset (s : Supply Id Party (fields Id Party (resultKind V)) afterOffset) :
    Supply Id Party (fields Id Party (resultKind V)) afterCharges :=
  add offsetRoot (offsetItem q x comparison V) s

def stillNeeded (n : Paragraph) :=
  match n with
  | ⟨.liability,⟨2,_⟩⟩ => false
  | _ => leftOver n

theorem needed_exact (u : Paragraph) : stillNeeded u = true ↔ afterOffset u := by
  unfold stillNeeded afterOffset exceptFor
  split
  · exact iff_of_false (by decide) (fun h => h.2 rfl)
  rename_i h
  rw [remaining_exact]
  exact ⟨fun e => ⟨e,fun eq => by subst u; exact h (by decide) rfl⟩,fun e => e.1⟩

theorem count_needed :
    (ParagraphReview.paragraphs.filter fun n => stillNeeded (leader n)).length = 92 ∧
    (roots.filter stillNeeded).length = 72 := ⟨rfl,rfl⟩

end Obligations.Audit.BookFill
