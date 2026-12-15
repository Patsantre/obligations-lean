import Audit.BookProceedsBridge
import Audit.BookProceedsPosition
import Audit.BookProceedsRoute
import Audit.BookProceedsDoc
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

variable (e : Edit) (cash : Nat)
local notation "D" => allocation e cash

def junior := (allocation e cash).toSurety
def successor := amountOf (allocation e cash).remaining.surety

theorem amounts :
    junior e cash ≤ 1000 ∧ (D).remaining.surety = 1000 - junior e cash ∧
    successor e cash = min 350 (750 - junior e cash) := by
  simp only [junior,successor,amountOf,allocation]
  omega

theorem hasAmount (live : junior e cash < 1000) :
    linkData D (successor e cash) := by
  have h := (amounts e cash).2.1
  apply readPosition
  · exact allPosition _ (Nat.zero_le _) (by omega)
  omega

theorem amountRequired (r : DebtPath String)
    (path : pathLink r limited D provedIV 5 endDate enteredIV examined) :
    r.amount = successor e cash := by
  by_cases h : junior e cash < 1000
  · exact linkedAmount r (hasAmount e cash h) path
  have zero : (D).remaining.surety = 0 := by have := (amounts e cash).2.1; omega
  have eq : positionOf D = positionOf (sample (D).remaining.surety) := rfl
  rw [zero] at eq
  obtain ⟨_,_,_,_,_,_,p,hp,_⟩ := path
  have wrong : positionOf D = none := eq
  unfold positionOf at wrong
  rw [hp] at wrong
  contradiction

theorem old_iff : follows D ↔ junior e cash ≤ 400 := by
  have eq := (amounts e cash).2.2
  constructor
  · intro h
    have val : 350 = successor e cash := amountRequired e cash continued h
    omega
  intro le
  have data := hasAmount e cash (by omega)
  rw [show successor e cash = 350 by omega] at data
  exact keepPath _ data

theorem paper (live : junior e cash < 750) : documented D := by
  have := (amounts e cash).2.1
  exact evidenceOf _ (allDoc _ (by omega) (by omega))

theorem rebuilt_iff :
    (∃ route, rebuild D = some route ∧ PathOK route ∧
      pathLink route limited D provedIV 5 endDate enteredIV examined) ↔ junior e cash < 750 := by
  have lim := (amounts e cash).2.2
  constructor
  · rintro ⟨route,_,ok,h⟩
    have val := amountRequired e cash route h
    have pos := ok.positive
    omega
  intro live
  have h := hasAmount e cash (by omega)
  obtain ⟨r,eq,st⟩ := readRoute (successor e cash) (by omega) (allRoute _ (by omega) (by omega))
  exact ⟨r,(recomputed h).trans eq,st.1,connect h st⟩

theorem estate (live : junior e cash < 750) :
    ∃ r, rebuild D = some r ∧ reconciled r (successor e cash) ∧
      pathLink r limited D provedIV 5 endDate enteredIV examined ∧
      (estateInput r).ledger.debt.claim.quantity = min 100 (500 - junior e cash) ∧
      amountsAfter r = some (min 80 (480-junior e cash),some (min 50 (480-junior e cash))) := by
  have lim := (amounts e cash).2.2
  have h := hasAmount e cash (by omega)
  obtain ⟨r,eq,st⟩ := readRoute (successor e cash) (by omega) (allRoute _ (by omega) (by omega))
  refine ⟨r,(recomputed h).trans eq,st,connect h st,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,amt,after⟩ := st
  rw [amt,after]
  simp only [Option.some.injEq,Prod.mk.injEq]
  omega

end Obligations.Audit.BookEarlySale
