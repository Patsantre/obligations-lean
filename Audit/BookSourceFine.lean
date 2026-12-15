import Audit.BookSourceScope
import Audit.BookFineTests
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
open BookFine
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : BookSanctions.Case K P) (ok : BookSanctions.valid q)
  (z : Ledger (refs q) (plan q)) (hz : realized (refs q) (plan q) (input q) q.reading z)

theorem fine_unchanged (n : Option Nat) (chosen : z (index (refs q) .review) n) :
    links (refs q) (plan q) (input q) q.reading z (sheet q n) ↔
      ∀ m, document q = some m → n = m := by
  obtain ⟨x,wx,ex⟩ := hz (index (refs q) .review) ⟨_,rfl,rfl⟩
  rw [ex] at chosen
  change x = n at chosen
  subst x
  constructor
  · intro fit
    obtain ⟨u,wu,eu⟩ := hz (index (refs q) .basis) ⟨_,rfl,rfl⟩
    exact fun m h => fit .basis rfl u (by rw [eu]; rfl) wu true m h
  intro doc
  have allowed : BookSanctions.allowed q n := ⟨wx.1,(document_exact q ok n).mp doc⟩
  obtain ⟨rows,w⟩ := (range_exact q ok n).mpr allowed
  have all := RegistryIdentity.extract (refs q) (book q) _ _ (_,rows) w
  intro i on y mem wy
  obtain ⟨u,wu,fit⟩ := all (index (refs q) i) ⟨_,rfl,rfl⟩
  have det (d : fixed (number (refs q) (index (refs q) i)) = true) :=
    fixed_same _ d _ _ _ _ ((BookFine.valid q ok) i on).1 wy wu
  have eq : y = u := by
    cases i with
    | review =>
      rw [ex] at mem
      have e : n = u := fit .review rfl rfl true _ rfl
      exact Eq.trans (Eq.symm (show n = y from mem)) e
    | basis | clause | amount =>
      exact det rfl
  subst y
  exact fit i rfl rfl

theorem fine_any : extendible (refs q) (plan q) (input q) q.reading z :=
  ((works_exact _ _ _ _).mp (certified q ok) _ rfl).2.2 z hz

end Obligations.Audit.BookAnswers
