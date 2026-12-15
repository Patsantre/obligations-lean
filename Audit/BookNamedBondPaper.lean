import Audit.BookPartiesBenefits
import Audit.BookPrioritySheetComplete
import Audit.BookGuarantorTests
import Audit.BookSecurityGapsCore
namespace Obligations.Audit.BookNamedBond
open Surety BookFill BookFill.ChargeTests

structure Paper where
  debtor : String
  creditor : String
  signer : String
  debt : String
  form : Formation
  start : Nat
  deriving DecidableEq

def terms (p : Paper) : Terms String String :=
  { limited.opening.terms with debtor := p.debtor, creditor := p.creditor, surety := p.signer, formation := p.form, scope := .specified p.debt, effectiveFrom := p.start }

def reference (f : Formation) (n : Nat) : Paper := ⟨"Д","К","П","поставка",f,n⟩
def established : Formation → Bool
  | .writtenAgreement | .writtenOfferAccepted | .byLaw true => true
  | _ => false

def aligned (p : Paper) :=
  p.debtor = "Д" ∧ p.creditor = "К" ∧ p.signer = "П" ∧ p.debt = "поставка"

def linked (p : Paper) :=
  (terms p).check = .ok () ∧ (terms p).selects "поставка" "Д" "К" = true ∧
    (terms p).surety = limited.opening.terms.surety

theorem matching (p : Paper) : linked p ↔ aligned p ∧ established p.form = true := by
  rw [linked,BookGuarantor.form_iff,BookGuarantor.selection]
  unfold BookGuarantor.formed
  change (_ ∧ _ ∧ _ ∧ _ ∧ True) ∧
    ("Д" = p.debtor ∧ "К" = p.creditor ∧ (Scope.specified p.debt = .specified "поставка" ∨
     Scope.specified p.debt = .allExistingAndFuture)) ∧ p.signer = "П" ↔ _
  constructor
  · rintro ⟨⟨_,_,_,f,_⟩,⟨d,c,s|s⟩,n⟩
    · refine ⟨⟨d.symm,c.symm,n,Scope.specified.inj s⟩,?_⟩
      change p.form = .writtenAgreement ∨ p.form = .writtenOfferAccepted ∨ p.form = .byLaw true at f
      rcases f with h|h|h <;> rw [h] <;> rfl
    cases s
  rcases p with ⟨d,c,n,k,f,t⟩
  rintro ⟨⟨rfl,rfl,rfl,rfl⟩,good⟩
  refine ⟨⟨by change "Д" ≠ "П";decide,by change "К" ≠ "П";decide,by change "К" ≠ "Д";decide,?_,trivial⟩,⟨rfl,rfl,.inl rfl⟩,rfl⟩
  change f = .writtenAgreement ∨ f = .writtenOfferAccepted ∨ f = .byLaw true
  change established f = true at good
  cases f <;> try contradiction
  all_goals first | decide | cases ‹Bool› <;> first | contradiction | decide

theorem identity (p : Paper) (h : linked p) : p = reference p.form p.start := by
  rcases p with ⟨d,c,n,k,f,t⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ((matching _).mp h).1
  rfl

inductive Act where | obtain (person : String)

def original := BookParties.promise "Д" "К" "П" (by decide) Act.obtain

theorem separate :
    BookParties.right original ⟨"К","Д",.perform (.obtain "П")⟩ ∧
      ∀ who what, ¬ BookParties.right original ⟨who,"П",what⟩ :=
  BookParties.named_surety "Д" "К" "П" (by decide) (by decide) Act.obtain

end Obligations.Audit.BookNamedBond
