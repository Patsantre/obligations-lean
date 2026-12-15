import Audit.BookTermRegisterDemand
namespace Obligations.Audit.BookTermRegister
open PerformanceTerm ReciprocalPerformance BookClock BookReceipt RecipientPayment
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

open BookReceiveRegister (inBoth)
variable (x : Ledger) (v : Version) (d : Nat)

def dates := (v.cal.lastDay v.lastPay + 1) :: (v.reasonable+1) ::
  (v.demand.day.getD 0) :: BookReceiveRegister.events x.1.2

theorem staticStart (w : Bool) (same : received x w (d+1) = received x w d) :
    start x v w (d+1) = start x v w d := by
  cases e : start x v w d with
  | none =>
    rw [notYet,same]
    exact (notYet ..).mp e
  | some k =>
    obtain ⟨le,rest⟩ := (starts ..).mp e
    exact (starts ..).mpr ⟨by omega,rest⟩

theorem staticEntry (h : d+1 ∉ dates x v) :
    entry x v (d+1) = entry x v d := by
  simp only [dates,List.mem_cons,not_or] at h
  obtain ⟨a,b,c,e⟩ := h
  have r (w : Bool) : received x w (d+1) = received x w d := by
    simp only [received,BookReceiveRegister.constant _ _ e]
  have k : observed v.demand (d+1) = observed v.demand d := by
    unfold observed
    cases hd : v.demand.day with
    | none => rfl
    | some t =>
      rw [hd] at c
      change d+1 ≠ t at c
      simp [show t ≤ d+1 ↔ t ≤ d by omega]
  have o (w : Bool) : outcome x v w (d+1) = outcome x v w d := by
    simp only [outcome,advance,refuse,staticStart x v d w (r w),r w,
      show v.cal.lastDay v.lastPay < d+1 ↔ v.cal.lastDay v.lastPay < d by omega]
  simp only [entry,o,ask,demand,delay,k,show v.reasonable < d+1 ↔ v.reasonable < d by omega]

abbrev Case := Ledger × Version
def result (c : Case) := entry c.1 c.2
def agree (p q : Case) :=
  (dates p.1 p.2 ++ dates q.1 q.2).all fun i => decide (result p i = result q i)

theorem agreeExact (p q : Case) : agree p q = true ↔ result p = result q := by
  simp only [agree,List.all_eq_true,decide_eq_true_eq,result]
  constructor
  · intro all
    funext i
    induction i with
    | zero => exact all 0 (by simp [dates,BookReceiveRegister.events])
    | succ i ih =>
      by_cases t : i+1 ∈ dates p.1 p.2 ++ dates q.1 q.2
      · exact all _ t
      simp only [inBoth,not_or] at t
      rw [staticEntry _ _ _ t.1,staticEntry _ _ _ t.2,ih]
  intro e i _
  rw [e]

end Obligations.Audit.BookTermRegister
