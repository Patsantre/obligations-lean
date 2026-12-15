import Audit.BookFineJoint
import Audit.BookSanctionTests
namespace Obligations.Audit.BookFine
open Consistency Composition Paragraphs RegistryIdentity BookReadings BookSanctions
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : BookSanctions.Case K P)

theorem full_range (ok : BookSanctions.valid q) (o : Bool → Option Nat) :
    (∃ x, Witness (registry (refs q) (plan q) (fun _ => True)) (date q) (o,x)) ↔
      o false = some q.terms.court.accrued.amount ∧ allowed q (o true) := by
  have shape (eq : o false = some q.terms.court.accrued.amount) :
      o = sheet q (o true) := by funext b; cases b; exact eq; rfl
  constructor
  · rintro ⟨x,w⟩
    have all := RegistryIdentity.extract (refs q) (book q) _ _ (o,x) w
    obtain ⟨v,_,fit⟩ := all (index (refs q) .review) ⟨_,rfl,rfl⟩
    have eq : o false = some q.terms.court.accrued.amount := fit .review rfl rfl false _ rfl
    refine ⟨eq,(range_exact _ ok _).mp ⟨x,?_⟩⟩
    rw [← shape eq]
    exact w
  · rintro ⟨eq,w⟩
    obtain ⟨x,h⟩ := (range_exact _ ok _).mpr w
    exact ⟨x,by rw [← shape eq] at h; exact h⟩

theorem downstream (ok : BookSanctions.valid q) (x : Option Nat) :
    possible q x ↔ ∃ z, Witness (BookSanctions.model q) (atDate q) z ∧ z.choice = x := by
  rw [range_exact q ok,BookSanctions.extend q ok]

open BookSanctionTests

theorem minimum :
    possible (ctx tiny) none ∧ ¬possible (ctx tiny) (some 0) ∧ ¬possible (ctx tiny) (some 1) ∧
    possible alternate (some 1) ∧ ¬possible alternate none := by
  simp only [range_exact _ tiny_ok,range_exact _ alternate_ok,unfiled _ tiny_ok rfl,
    unfiled _ alternate_ok rfl]
  exact ⟨trivial,id,id,⟨by decide,by decide⟩,id⟩

example (n : Nat) : possible (ctx pending) (some n) ↔ 12 ≤ n ∧ n ≤ 39 :=
  (range_exact _ before _).trans (unfiled _ before rfl _)

example (x : Option Nat) : possible (ctx policy) x ↔ x = some 16 :=
  (range_exact _ checked _).trans (filed _ checked (doc := doc 16) rfl rfl x)

end Obligations.Audit.BookFine
