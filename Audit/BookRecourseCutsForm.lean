import Audit.BookRecourseCutsUnique
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation Recourse BookSolidaryCuts BookDemand BookLossShare
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k face : Nat}

variable (es : List (ExternalEvent n)) (u : Case n face) (q : Nat)

def finalAccount := (closing es u.payer q face).1

def consequences :=
  (∀ j, (finalAccount es u q).claimAmount j = 0) ∧
  (closing es u.payer q face).2 = cash es + q - face ∧
  (∀ terms, settle (finalAccount es u q) u.division u.payer (recovery u) terms =
    settle ((accountAt es face).post u.payer q) u.division u.payer (recovery u) terms) ∧
  (∀ terms, settle (finalAccount es u q) u.division u.payer (recovery u) (some terms) =
    .agreement terms) ∧
  settle (finalAccount es u q) u.division u.payer (recovery u) none = .statutory (recovery u).gross ∧
  let single := (effectiveSetoff (BookLossShare.start n face) u.payer (cash es + q)).1
  (∀ j, single.claimAmount j = 0) ∧
    ∀ terms, settle (finalAccount es u q) u.division u.payer (recovery u) terms =
      settle single u.division u.payer (recovery u) terms

theorem consequencesExact (ok : valid (opening n face) es) :
    consequences es u q ↔ complete es u.payer q face := by
  have e := completeExact es u.payer q ok
  constructor
  · intro h
    apply e.mp
    have g := h.2.2.2.2.1
    by_cases yes : (finalAccount es u q).attributed u.payer = face
    · exact yes
    simp [settle,yes] at g
  intro h
  have paid : (finalAccount es u q).attributed u.payer = face := e.mpr h
  obtain ⟨_,left,done⟩ := (closed es u.payer q ok).mpr h.2
  obtain ⟨fullPay,fullDone⟩ := BookLossShare.full u.payer (cash es + q) h.2
  exact ⟨done,left,form_independent (accountAt es face) u.payer q u.division (recovery u),
    fun terms => (priority _ _ _ _ terms paid).1,
    by simp [settle,paid],fullDone,fun terms => by simp [settle,paid,fullPay]⟩

theorem short (ok : valid (opening n face) es) (miss : ¬ complete es u.payer q face)
    (terms : Option (Fin n → List Act)) :
    settle (finalAccount es u q) u.division u.payer (recovery u) terms = .pending := by
  have no : (finalAccount es u q).attributed u.payer ≠ face :=
    fun h => miss ((completeExact es u.payer q ok).mp h)
  exact if_neg no

def ready := decide (credited es u.payer = cash es ∧ face ≤ cash es + q) && accepts u

theorem readyExact (ok : valid (opening n face) es) :
    ready es u q = true ↔ consequences es u q ∧ ∃ b, enough u b := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq,acceptsExact,consequencesExact _ _ _ ok]
  rfl

end Obligations.Audit.BookRecourseCuts
