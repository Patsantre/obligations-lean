import Audit.BookCoincideHealth
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

open Death
variable [DecidableEq P]

structure Statement (P : Type) where
  record : Arrears P
  rights : List (Obligation P Nat)

def statement (payer : P) (z : Arrears P) : Statement P := ⟨z,payable payer z⟩

theorem accurate (payer : P) (z : Arrears P) :
    (statement payer z).record = z ∧ faithful (statement payer z).rights := ⟨rfl,safe _ _⟩

theorem distinct_records (payer : P) (n : Nat) (reason : String) :
    let a := fun rule => statement payer (Arrears.forRecipient payer payer n rule)
    (a .unresolved).record = .identityUnresolved n ∧
    (a .ordinary).record = .extinguishedByIdentity n ∧
    (a (.byNature reason)).record = .claim payer n ∧
    (a (.byStatute reason)).record = .claim payer n ∧
    ∀ rule, (a rule).rights = [] := by
  simp [statement,Arrears.forRecipient]
  intro rule
  cases rule <;> simp [payable,demand]

def tm (day : Nat) : Moment := ⟨day,0⟩

def award (amount : Nat) : MaintenancePayments.Award String :=
  {payer := "супруг",recipient := "потерпевшая",purpose := .injuryToLifeOrHealth,
    initialAmount := amount,
    first := {dueDay := 5,method := .specialStatute ⟨1,1,by decide,by decide⟩},
    second := {dueDay := 35,method := .specialStatute ⟨1,1,by decide,by decide⟩},successive := by decide}

def application (who : String) (day : Nat) (eligible : Bool) : Applicant String :=
  ⟨who,.decided eligible (tm 14),.decided false (tm 1),tm day,.decided true (tm day)⟩

def review (amount paid cut : Nat) (apps : List (Applicant String)) (rule : IdentityRule) :=
  let e : Event String := ⟨"смерть","потерпевшая",tm 12,.decided true (tm 12)⟩
  let wires : List (MaintenancePayments.Transfer String String) :=
    if paid = 0 then [] else [⟨⟨"банк А","банк Б","Москва",some 7,some 8⟩,paid,.absent⟩]
  (e.healthArrears (award amount) wires (tm 134) (tm cut) (tm 150) apps rule).map
    (statement "супруг")

theorem actual :
    SystematicSuccession.health "супруг" = .ok (.identityUnresolved 100) ∧
    review 100 0 20 [application "супруг" 18 true] .ordinary =
      .ok ⟨.extinguishedByIdentity 100,[]⟩ ∧
    review 100 0 20 [application "супруг" 18 true] (.byNature "условие примера") =
      .ok ⟨.claim "супруг" 100,[]⟩ ∧
    review 100 0 20 [application "дочь" 18 true] .ordinary =
      .ok ⟨.claim "дочь" 100,[⟨"супруг","дочь",.perform 100⟩]⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCoincide
