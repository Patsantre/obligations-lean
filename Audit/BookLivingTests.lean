import Audit.BookLivingTable
import Audit.BookLivingLedger
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

open BookExit PersonalLiquidationConsistency

def over : Account String := {BookCashExitTests.account with
  due := 7, rest := 4, positive := by decide, smaller := by decide}

theorem conflict (s : Sequence) :
    over.due-over.rest = 3 ∧ ¬ supportLaw over s := by
  rw [termination]; exact ⟨rfl,fun h => absurd h.2 (by decide)⟩

def two : Positive := ⟨2,by decide⟩
def three : Positive := ⟨3,by decide⟩

theorem path :
    subsistenceSchedule .lifetimeMaintenance 2 (localLevel two)
      [localLevel three,localLevel two,localLevel three] = .ok [3,3,3] ∧
    installmentAmount .lifetimeMaintenance 2 (standard two two 0) = .ok 2 :=
  ⟨rfl,rfl⟩

theorem fractional :
    installmentAmount .otherDirectSupport 1 (standard two three 0) = .error .roundingNeeded ∧
    installmentAmount .otherDirectSupport 1 (standard two three 0) (some 2) = .ok 2 ∧
    installmentAmount .otherPayment 1 (standard two three 0) (some 2) = .error .outsideArticle318 :=
  ⟨rfl,rfl,rfl⟩

theorem missing :
    let unknown : Minimum := ⟨.unknown,some three⟩
    let absent : Minimum := ⟨.notEstablished,some three⟩
    installmentAmount .injuryToLifeOrHealth 1 (.subsistence (localLevel two) unknown 0) =
      .error .regionalStatusUnknown ∧
    installmentAmount .injuryToLifeOrHealth 1 (.subsistence (localLevel two) absent 0) =
      .ok 3 := ⟨rfl,rfl⟩

def sample : Pair String :=
  ⟨"Д","К",.otherDirectSupport,by decide,2,two,three,two,1,2,by decide,
    fun _ => 0,fun i => match i with | .first => some 9 | .second => some 1⟩

theorem protected_pair :
    let w := sample.makeAward.toOption.get (by rfl)
    sample.makeAward = .ok w ∧
    MaintenanceConsistency.due (B := Unit) (L := Unit) ⟨w,[]⟩ 2 .first = .ok 9 ∧
    MaintenanceConsistency.due (B := Unit) (L := Unit) ⟨w,[]⟩ 2 .second = .ok 3 :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookLiving
