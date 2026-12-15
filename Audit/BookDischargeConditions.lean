import Audit.BookDischargeParts
import Obligations.SuretyLifecycle
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def approved (old : Conditions) (a : Amendment) (day asOf : Nat) :=
  a.specific.any (fun yes => yes.receivedOn ≤ asOf && yes.coversFrom ≤ day) ||
  (!a.otherDisadvantageEstablished && (a.advance.getD {}).includes old a.revised)

theorem fallback (old : Conditions) (a : Amendment) (day asOf : Nat)
    (effective : a.effectiveOn ≤ day) (h : approved old a day asOf = false)
    (notSplit : a.cappedIncreases = none) :
    reading old (some a) day asOf = ⟨a.revised,old⟩ := by
  unfold approved at h
  simp only [reading,Nat.not_lt_of_ge effective,if_false,h,notSplit,Option.elim,Bool.false_eq_true]

theorem accepted (old : Conditions) (a : Amendment) (day asOf : Nat)
    (effective : a.effectiveOn ≤ day) (h : approved old a day asOf = true) :
    reading old (some a) day asOf = ⟨a.revised,a.revised⟩ := by
  unfold approved at h
  simp only [reading,Nat.not_lt_of_ge effective,if_false,h,if_true]

theorem between (old : Conditions) (a : Amendment) (day asOf : Nat) :
    let principal := (reading old (some a) day asOf).surety.principal
    min old.principal a.revised.principal ≤ principal ∧
    principal ≤ max old.principal a.revised.principal := by
  simp only [reading]
  split <;> simp only <;> try omega
  split <;> try omega
  cases a.cappedIncreases <;> simp only [Option.elim,CappedIncreases.cover] <;> omega

theorem refusal_persists (r : Refusal P) (debtor creditor surety : P) (tranche day later : Nat)
    (yes : r.ends debtor creditor surety tranche day = true) (order : day ≤ later) :
    r.ends debtor creditor surety tranche later = true := by
  simp only [Refusal.ends,Bool.and_eq_true,decide_eq_true_eq] at yes ⊢
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := yes
  exact ⟨⟨⟨⟨⟨⟨a,Nat.le_trans b order⟩,c⟩,d⟩,e⟩,f⟩,g⟩

theorem maturity (t : Lifecycle.Tranche) (cal : PerformanceTerm.Calendar) (signed : Date)
    (day : Nat) (acc : Option Acceleration) :
    ({t with acceleration := acc} : Lifecycle.Tranche).windowAt cal signed .absent day =
      t.windowAt cal signed .untilActualPayment day := by
  simp only [Lifecycle.Tranche.windowAt,window]

end Obligations.Audit.BookDischarge
