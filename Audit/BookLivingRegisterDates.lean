import Audit.BookLivingRegisterLedger
namespace Obligations.Audit.BookLivingRegister
open MaintenancePayments MaintenanceConsistency PaymentAllocation Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def events (f : Dossier) : List Nat :=
  0 :: f.award.first.dueDay :: f.award.second.dueDay ::
    f.transfers.map fun t => t.wire.performanceDay.getD 0

theorem fixedLedger (a : Award Nat) (ts : List Wire) (d : Nat)
    (h : d+1 ∉ ts.map (fun t => t.wire.performanceDay.getD 0)) :
    a.ledgerThrough ts (d+1) = a.ledgerThrough ts d := by
  have aux (ls : List Wire) (no : d+1 ∉ ls.map (fun t => t.wire.performanceDay.getD 0))
      (z : Nat × Ledger) :
      ls.foldlM (a.postTransfer (d+1)) z = ls.foldlM (a.postTransfer d) z := by
    induction ls generalizing z with
    | nil => rfl
    | cons t xs ih =>
      simp only [List.map,List.mem_cons,not_or] at no
      have eq : a.postTransfer (d+1) z t = a.postTransfer d z t := by
        cases e : t.wire.performanceDay with
        | none => simp [Award.postTransfer,e]
        | some i =>
          have ne := no.1
          rw [e] at ne
          change d+1 ≠ i at ne
          simp [Award.postTransfer,e,show d+1 < i ↔ d < i by omega]
      rw [List.foldlM,List.foldlM,eq]
      cases a.postTransfer d z t with
      | error err => rfl
      | ok state => exact ih no.2 state
  unfold Award.ledgerThrough
  rw [aux ts h]

theorem fixedCut (f : Dossier) (d : Nat) (no : d+1 ∉ events f) :
    observed f (d+1) = observed f d := by
  simp only [events,List.mem_cons,not_or] at no
  obtain ⟨_,a,b,c⟩ := no
  have ledger := fixedLedger f.award _ _ c
  have same (s : Side) : due f (d+1) s = due f d s := by
    have ne : d+1 ≠ (f.award.period s).dueDay := by cases s;exact a;exact b
    simp only [due,ledger,principal,show d+1 < (f.award.period s).dueDay ↔
      d < (f.award.period s).dueDay by omega]
  simp only [observed,ledger,same]

def compareDays (f g : Dossier) :=
  (events f ++ events g).all fun d => decide (observed f d = observed g d)

theorem compareExact (f g : Dossier) :
    compareDays f g = true ↔ observed f = observed g := by
  simp only [compareDays,List.all_eq_true,decide_eq_true_eq,BookReceiveRegister.inBoth]
  constructor
  · intro all
    funext d
    induction d with
    | zero => exact all 0 (by simp [events])
    | succ d ih =>
      by_cases e : d+1 ∈ events f ∨ d+1 ∈ events g
      · exact all _ e
      rw [not_or] at e
      rw [fixedCut f d e.1,fixedCut g d e.2,ih]
  intro h d _
  rw [h]

end Obligations.Audit.BookLivingRegister
