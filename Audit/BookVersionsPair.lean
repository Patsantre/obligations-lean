import Audit.BookVersionsAll
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin
open BookBankGap (result lo hi)
variable (src : I → Source P r)
local notation "Docs" => inputs src
local notation "Books" => books src
local notation "Ties" => ties src
local notation "Linked" => linkedTopic (books src) (ties src)

theorem pair (two : Bool → Source P r) (n m : Int)
    (a : (two false).difference = some n) (b : (two true).difference = some m)
    (court : courtRef (two false) = courtRef (two true))
    (bank : question two false = question two true) :
    JointlyRealizable (combined two) ↔
      (two false).penalty = (two true).penalty ∧
        n + (fee (two false) : Int) = m + (fee (two true) : Int) := by
  rw [simultaneous_revisions]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p false true ⟨congrArg Prod.fst court,congrArg Prod.snd court⟩,h false true n m bank a b⟩
  rintro ⟨p,h⟩
  constructor
  · intro i j _
    cases i <;> cases j <;> first | rfl | exact p | exact p.symm
  intro i j x y _ ex ey
  cases i <;> cases j <;> simp only [a,b,Option.some.injEq] at ex ey <;>
    subst x <;> subst y <;> first | rfl | exact h | exact h.symm

end Obligations.Audit.BookFill.Versions
