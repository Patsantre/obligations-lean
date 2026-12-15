import Audit.BookPauseGrounds
namespace Obligations.Audit.BookPause
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
variable {K P : Type}

def bank := BookBank.file BookBeneficiary.ledger false
def hold (term : Nat) (why : Suspicion String) (known : Option Moment) (proof : Option Bool)
    (effect : Option Bool := none) : Hold String :=
  ⟨⟨13,2⟩,.days term,[⟨why,known,proof⟩],none,effect⟩

def proc (pause : Hold String) : Proceedings String String :=
  {guarantee := "г",demand := "т",hold := some pause}

def reason := Suspicion.eventAbsent "неплатёж"
def early := some (Moment.mk 13 1)
def good := hold 7 reason early (some true)
def dubious := hold 7 reason early none
def bad := hold 7 (.other "нет лимита") early (some true)

def permission (h : Hold String) (t : Moment) :=
  (suspensionAt bank (proc h) t).map fun s => s.map (fun x => x.authority t)

theorem evidence_test :
    permission good ⟨20,9⟩ = .ok (some .justified) ∧
    permission good ⟨21,0⟩ = .ok (some .unjustified) ∧
    permission dubious ⟨14,1⟩ = .ok (some .undetermined) ∧
    permission bad ⟨14,1⟩ = .ok (some .unjustified) ∧
    permission (hold 7 reason (some ⟨13,3⟩) (some true)) ⟨14,1⟩ = .ok (some .unjustified) := by
  repeat' first | apply And.intro | rfl

def damagesFor (h : Hold String) (who : String) (cause : Option Bool) :=
  damages bank (proc h) {guarantee := "г",demand := "т", losses := [("расход",⟨who,⟨14,1⟩,⟨15,1⟩,cause,some 20⟩)]} ⟨16,1⟩

def reimbursement (who : String) : Obligation String (Transfer String) :=
  ⟨"банк",who,.perform ⟨.money "RUB",20⟩⟩

theorem damages_test :
    damagesFor good "фонд" (some true) = .ok [] ∧
    damagesFor bad "фонд" (some true) = .ok [reimbursement "фонд"] ∧
    damagesFor bad "наследник" (some true) = .ok [reimbursement "наследник"] ∧
    damagesFor bad "наследник" none = .error .causalLink ∧
    damagesFor dubious "фонд" (some true) = .error .holdUnresolved := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookPause
