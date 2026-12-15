import Audit.BookWarningTable
namespace Obligations.Audit.BookWarning
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def recourse : List Transfer :=
  [⟨3,.debtorToSurety,90⟩,⟨4,.creditorToDebtor,50⟩,⟨4,.debtorToSurety,200⟩,
    ⟨5,.creditorToDebtor,240⟩]

theorem closing :
    replay (initial 3 290 .recourseAgainstDebtor) recourse =
      some ⟨5,.recourseAgainstDebtor,290,290,290⟩ ∧
    replay (initial 3 290 .refundFromCreditor) recourse = none := by decide

theorem rejected :
    possible [⟨3,.creditorToSurety,100⟩,⟨4,.debtorToSurety,190⟩] = false ∧
    possible [⟨3,.creditorToDebtor,1⟩,⟨4,.debtorToSurety,1⟩] = false ∧
    possible [⟨4,.debtorToSurety,1⟩,⟨3,.creditorToDebtor,1⟩] = false ∧
    possible [⟨3,.creditorToSurety,291⟩] = false ∧
    possible [⟨3,.creditorToSurety,290⟩] = true := by decide

theorem same_day :
    (PaymentNotice.mk true (.received 3) true false).awareness 2 3 = .informedBeforePaying ∧
    (PaymentNotice.mk true (.received 3) false false).awareness 2 3 = .uninformed := by decide

/-- Keep the original file and chronology. Only exclude objections that
are barred under the primary reading at this particular hearing. -/
def primaryEntries (review asOf : Nat) (ds : List DisclosedDefence) :=
  ds.filter fun d => !(d.communication.lastOpportunity == review &&
    d.communication.objectionKnownFrom ≤ asOf &&
    primary d.communication == .cannotRaiseAgainstSurety)

def primaryClaim (f : RecoveryFile K P) (d : Debt K P) (review asOf : Nat)
    (ds : List DisclosedDefence) :=
  transferredClaim f d review asOf (primaryEntries review asOf ds)

theorem original_facts (review asOf : Nat) (ds : List DisclosedDefence) (d : DisclosedDefence) :
    d ∈ primaryEntries review asOf ds ↔ d ∈ ds ∧
      (d.communication.lastOpportunity = review → d.communication.objectionKnownFrom ≤ asOf →
        primary d.communication ≠ .cannotRaiseAgainstSurety) := by
  by_cases a : d.communication.lastOpportunity = review <;>
    by_cases b : d.communication.objectionKnownFrom ≤ asOf <;>
    simp [primaryEntries,List.mem_filter,a,b]

def paidLater : RecoveryFile String String :=
  {BookFill.ChargeTests.loan with journal := [⟨"поставка",6,.principal,2100,some "поручительство"⟩]}

def disputed : Debt String String := ⟨"поставка","Д","К",2100,{},{}⟩

theorem concrete_difference :
    let ds := [DisclosedDefence.mk (.suspendedPrice 600) exampleNotice]
    transferredClaim paidLater disputed 5 6 ds = .ok (some ⟨"Д","П",.perform 1500⟩) ∧
    primaryClaim paidLater disputed 5 6 ds = .ok (some ⟨"Д","П",.perform 2100⟩) ∧
    primaryClaim paidLater disputed 4 6 ds = .error .contestedTimeline := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookWarning
