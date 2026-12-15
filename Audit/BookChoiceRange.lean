import Audit.BookEventDocket
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Origin Documents
open IndependentGuarantee.GuarantorLiability (Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)

open CourtAwardRange
abbrev CourtId (P : Type) := Damages.Ref String P × Moment × Moment

def selectAmount (wish : Option Nat) : Awards → Option Nat
  | .openMinimum => none
  | .interval first last =>
    match wish with
    | none => some first
    | some n => some (min last (max first n))

theorem accepts (b : Awards) (live : ∃ n, b.admits n) (wish : Option Nat) :
    b.admits (selectAmount wish b) := by
  obtain ⟨x,h⟩ := live
  cases b with
  | openMinimum => exact trivial
  | interval l u =>
    cases x with
    | none => contradiction
    | some n =>
      change l ≤ n ∧ n ≤ u at h
      cases wish <;> simp only [selectAmount,Awards.admits] <;> omega

theorem keeps (b : Awards) (x : Option Nat) (ok : b.admits x) : selectAmount x b = x := by
  cases b <;> cases x <;> simp only [selectAmount,Awards.admits] at * <;> first | contradiction | rfl | (apply congrArg some; omega)

variable (q : BookSanctions.Case String P)
def decideAmount (wish : Option Nat) :=
  ((BookSanctions.domain q).toOption.map (selectAmount wish)).join

theorem selection (ok : BookSanctions.valid q) (wish : Option Nat) :
    BookSanctions.allowed q (decideAmount q wish) ∧
    (BookSanctions.allowed q wish → decideAmount q wish = wish) := by
  obtain ⟨b,eq,spec⟩ := BookSanctions.domain_exact q ok
  obtain ⟨n,h⟩ := BookSanctions.exists_choice q ok
  unfold decideAmount
  rw [eq]
  exact ⟨(spec _).mpr (accepts b ⟨n,(spec n).mp h⟩ wish),
    fun a => keeps b wish ((spec wish).mp a)⟩

end Obligations.Audit.BookFill.Events
