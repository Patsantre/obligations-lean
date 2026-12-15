import Audit.BookExit
namespace Obligations.Audit.BookExit
open Consistency Composition Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {P : Type} [DecidableEq P]
variable (a : Account P)

variable (provider : P) (vote : Evidence)
def fresh : Target String P := {a.key with duty := alternative a.key.duty}
def instrument : Novation.Security P := ⟨"обеспечение",.surety,a.key,provider,true,.whole⟩
def deed : Novation.Deed P :=
  {id := "новация",signed := t a 2,debtor := a.key.debtor,creditor := a.key.creditor,
   originals := [⟨a.key,⟨.money "RUB",.other "расходы или разница цен"⟩,.whole⟩],
   replacement := ⟨fresh a,⟨.ownership (fresh a).duty,.sale⟩,1,false,t a 5⟩,intent := .replace,
   debtorAssented := yes a,creditorAssented := yes a,form := yes a,essentialTerms := yes a,
   permittedByLawAndNature := yes a,securities := [instrument a provider],
   consents := [⟨(instrument a provider).id,a.key,fresh a,provider,t a 2,vote⟩]}

def atSigning : Assessment (Novation.Deed P) Unit :=
  ⟨deed a provider vote,t a 4,t a 6,()⟩

def changed (r : Novation.Result P) :=
  (deed a provider vote).apply (base a) (t a 4) (t a 6) = .ok r ∧
  r.status = .replaced ∧ r.ended = [(a.key,a.due)] ∧
  r.book.remaining a.key (t a 4) (t a 6) = .ok 0 ∧
  r.replacementClaim = .ok (some ⟨a.key.debtor,a.key.creditor,
    .perform (.ownership (fresh a).duty,1)⟩)

def novationLaw (kept : Bool) :=
  provider ≠ a.key.debtor ∧
  ∃ r o, changed a provider vote r ∧
    Witness (NovationConsentConsistency.model P) (atSigning a provider vote) o ∧
    o (instrument a provider) = .ok kept ∧
    (instrument a provider ∈ r.carried ↔ kept = true)

theorem novation_exact (kept : Bool) :
    novationLaw a provider vote kept ↔ provider ≠ a.key.debtor ∧
    (∃ r, changed a provider vote r) ∧
    (deed a provider vote).continues (instrument a provider) (t a 6) = .ok kept := by
  constructor
  · rintro ⟨distinct,r,o,ok,w,eq,_⟩
    have read : (deed a provider vote).continues (instrument a provider) (t a 6) =
        o (instrument a provider) := w.2 () _ _ ⟨distinct,rfl⟩
    exact ⟨distinct,⟨r,ok⟩,read.trans eq⟩
  · rintro ⟨distinct,⟨r,ok⟩,eq⟩
    obtain ⟨o,w⟩ := NovationConsentConsistency.consent_realizable (atSigning a provider vote) trivial
    have read : Except.ok kept = o (instrument a provider) := w.2 () _ _ ⟨distinct,eq.symm⟩
    have carry := ((deed a provider vote).apply_certified _ _ _ _ ok.1).2.2.2 ok.2.1
    have member : instrument a provider ∈ (deed a provider vote).securities.eraseDups := by
      exact List.Mem.head _
    refine ⟨distinct,r,o,ok,w,read.symm,?_⟩
    rw [carry,eq]
    simp [member]

end Obligations.Audit.BookExit
