import Audit.BookThirdRegisterCode
namespace Obligations.Audit.BookThirdRegister
open ThirdPartyPayment BookPayer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open SubstitutePerformance
open BookReceiveRegister (inBoth)

def refund {t : Nat} : DepositOutcome t → Nat
  | .lawfullyReturned k _ => k
  | _ => 0

def dates (v : Version) :=
  [0,v.setoff.readyDay,v.setoff.declaration.day.getD 0,
    v.deposit.lodged.day,refund v.deposit.outcome]

theorem unchangedReady (v : Version) (d : Nat)
    (h : d+1 ≠ v.setoff.readyDay) (k : d+1 ≠ v.setoff.declaration.day.getD 0) :
    ready v.setoff (d+1) ↔ ready v.setoff d := by
  unfold ready
  cases e : v.setoff.declaration.day with
  | none => simp
  | some n =>
    rw [e] at k
    change d+1 ≠ n at k
    simp [show n ≤ d+1 ↔ n ≤ d by omega,
      show v.setoff.readyDay ≤ d+1 ↔ v.setoff.readyDay ≤ d by omega]

theorem unchangedDeposit {t : Nat} (u : DepositOutcome t) (d : Nat)
    (h : d+1 ≠ t) (k : d+1 ≠ refund u) :
    u.creditVisible (d+1) = u.creditVisible d := by
  have e : t ≤ d+1 ↔ t ≤ d := by omega
  cases u with
  | held | collected => simp [DepositOutcome.creditVisible,e]
  | lawfullyReturned n _ =>
    change d+1 ≠ n at k
    simp [DepositOutcome.creditVisible,e,show d+1 < n ↔ d < n by omega]

theorem staticCode (v : Version) (d : Nat) (h : d+1 ∉ dates v) :
    code v (d+1) = code v d := by
  simp only [dates,List.mem_cons,not_or] at h
  obtain ⟨_,a,b,c,e,_⟩ := h
  simp only [code,events,offset,lodged,unchangedReady v d a b,unchangedDeposit _ d c e]

def agree (v w : Version) :=
  (dates v ++ dates w).all fun d => decide (code v d = code w d)

theorem agreeExact (v w : Version) : agree v w = true ↔ code v = code w := by
  simp only [agree,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all
    funext d
    induction d with
    | zero => exact all 0 (by simp [dates])
    | succ d ih =>
      by_cases h : d+1 ∈ dates v ++ dates w
      · exact all _ h
      simp only [inBoth,not_or] at h
      rw [staticCode v d h.1,staticCode w d h.2,ih]
  intro e d _
  rw [e]

end Obligations.Audit.BookThirdRegister
