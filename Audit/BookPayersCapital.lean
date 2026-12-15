import Audit.BookPayersRegister
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


def accepted := creditedCapital ls.reverse cs = .ok (sum Reimbursement.amount cs)

theorem capital (ord : CapitalSweep.Newest ls.reverse) :
    accepted ls cs ↔ ∃ ps, Legal ls cs ps := by
  rw [accepted,CapitalComplete.decision ls cs ord,←review_iff]
  cases review ls cs <;> simp

theorem room (date : singleDate cs t) (ord : CapitalSweep.Newest ls.reverse) :
    accepted ls cs ↔ namedOK ls cs ∧ principal cs + surety cs ≤ pool ls cs t := by
  rw [capital ls cs ord]
  constructor
  · rintro ⟨ps,h⟩
    obtain ⟨ok,l⟩ := (legal ls cs t date ps h.1).mp h
    exact ⟨ok,(feasible (ids ls cs) _ _ _ (nodup _)).mp
      ⟨_,_,shares _ _ _ h.1 .principal,shares _ _ _ h.1 .surety,l⟩⟩
  rintro ⟨ok,l⟩
  obtain ⟨a,b,fit⟩ := (feasible (ids ls cs) _ _ _ (nodup _)).mpr l
  let z := fun w : Reimburser => match w with | .principal => a | .surety => b
  have good : ∀ w, part (ids ls cs) (paidBy (free cs) w) (z w) := by
    intro w;cases w
    · exact fit.1
    exact fit.2.1
  obtain ⟨ps,acc,eq⟩ := distribute _ _ (nodup _) z good
  exact ⟨ps,(legal ls cs t date ps acc).mpr ⟨ok,by rw [eq,eq];exact fit.2.2⟩⟩

end Obligations.Audit.BookPayers
