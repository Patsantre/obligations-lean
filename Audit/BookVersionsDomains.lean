import Audit.BookVersionsIntervals
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events CourtAwardRange

variable (src : I → Source P r) (fixed : I → Prop)

def permitted (i : I) (x : Option Nat) :=
  BookSanctions.allowed (src i).court x ∧ (fixed i → x = (src i).penalty)

theorem permits_old (i : I) : permitted src fixed i (src i).penalty :=
  ⟨(src i).allowed,fun _ => rfl⟩

def singletonAward : Option Nat → Awards
  | none => .openMinimum
  | some n => .interval n n

theorem single_admits (x y : Option Nat) : (singletonAward x).admits y ↔ y = x := by
  cases x <;> cases y <;> simp [singletonAward,Awards.admits] <;> omega

theorem bounded (i : I) : ∃ b : Awards, ∀ x, permitted src fixed i x ↔ b.admits x := by
  by_cases h : fixed i
  · refine ⟨singletonAward (src i).penalty,fun x => ?_⟩
    rw [single_admits]
    exact ⟨fun p => p.2 h,fun eq => eq.symm ▸ permits_old src fixed i⟩
  obtain ⟨b,_,e⟩ := BookSanctions.domain_exact (src i).court (src i).valid
  exact ⟨b,fun x => ⟨fun p => (e x).mp p.1,fun p => ⟨(e x).mpr p,fun f => (h f).elim⟩⟩⟩

def overlap := ∀ i j, courtRef (src i) = courtRef (src j) →
  ∃ x, permitted src fixed i x ∧ permitted src fixed j x

theorem select_common (ok : overlap src fixed) (k : CourtId P × Question) :
    ∃ x, ∀ i, courtRef (src i) = k → permitted src fixed i x := by
  let J := {i : I // courtRef (src i) = k}
  let b := fun i : J => (bounded src fixed i.val).choose
  have spec (i : J) (x) : permitted src fixed i.val x ↔ (b i).admits x :=
    (bounded src fixed i.val).choose_spec x
  have pairs (i j : J) : ∃ x, (b i).admits x ∧ (b j).admits x := by
    obtain ⟨x,p,q⟩ := ok i.val j.val (i.property.trans j.property.symm)
    exact ⟨x,(spec i x).mp p,(spec j x).mp q⟩
  obtain ⟨x,h⟩ := interval_intersection b pairs
  exact ⟨x,fun i e => (spec ⟨i,e⟩ x).mpr (h ⟨i,e⟩)⟩

end Obligations.Audit.BookFill.Versions
