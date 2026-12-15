import Audit.BookRemedyRegisterLocal
namespace Obligations.Audit.BookRemedyRegister
open BookRemedies Consistency Composition ChoiceOfPerformance

theorem laterExact (f : File) (o : Option (Content Work)) (a : Account)
    (h : Witness (ChoiceConsistency.facultative Work) idle o) :
    later f o a ↔ f.claimForCorrection = true ∧ a = account f := by
  constructor
  · intro l
    have claim := ((l.1 _).mp (principal _ h)).1
    have actual := contractor f claim o h
    have acc : a.accept = (account f).accept := by
      have ha := l.2.2.1.trans actual.2.2.1.symm
      cases e : a.accept <;> cases k : (account f).accept <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
    have balance : a.lossDue = (account f).lossDue ∧ a.credited = (account f).credited := by
      by_cases use : offered f
      · have x := l.2.2.2.1 use
        have y := actual.2.2.2.1 use
        exact ⟨x.1.trans y.1.symm,x.2.1.trans y.2.1.symm⟩
      have x := l.2.2.2.2 use
      have y := actual.2.2.2.2 use
      exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩
    refine ⟨claim,?_⟩
    generalize account f = b at *
    cases a
    cases b
    simp_all only [Account.mk.injEq,and_self]
  · rintro ⟨claim,rfl⟩
    exact contractor f claim _ h

theorem attached (ns : Mail) (o : Option Goods)
    (h : Witness (ChoiceConsistency.alternative Goods) (question ns) o) :
    ∀ g, o = some g → (∀ rest, required .defective (ns ++ rest) = some g) ∧
      ∀ p d x, BookParties.right
        (BookParties.version "продавец" (.perform g) "покупатель" (by decide))
        ⟨p,d,.perform x⟩ ↔ p = "покупатель" ∧ d = "продавец" ∧ x = g := by
  intro g hg
  exact binding_sale _ _ (by decide) ns g ((selected ns _ h).symm.trans hg)

end Obligations.Audit.BookRemedyRegister
