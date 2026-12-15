import Audit.BookGuarantorShares
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open PluralObligation RecourseAllocation RecourseAllocation.Reimbursement
open CoSuretyAllocation (Settlement)
variable {n face : Nat}

variable (a : Shared n face) (paid : Payments n n) (l u : Fin n → Nat)

def reconcile :=
  a.external.remaining = 0 ∧
  ∃ d : Division n (sumMembers n a.outlay),
    (∀ i, l i ≤ d.amount i ∧ d.amount i ≤ u i) ∧
    ∃ p : Settlement a d, ∀ i j, paid i j ≤ p.amount i j

def valid :=
  a.external.remaining = 0 ∧
  (∀ i, receivedBy paid i ≤ a.outlay i) ∧
  (∀ i, least a paid l i ≤ most a paid u i) ∧
  sumMembers n (least a paid l) ≤ sumMembers n a.outlay ∧
  sumMembers n a.outlay ≤ sumMembers n (most a paid u)

theorem reconciliation : reconcile a paid l u ↔ valid a paid l u := by
  unfold reconcile valid
  rw [← bands]
  have fit (d : Division n (sumMembers n a.outlay)) :
      (∃ p : Settlement a d, ∀ i j, paid i j ≤ p.amount i j) ↔
      Fits paid (fun i => a.outlay i - d.amount i) (fun i => d.amount i - a.outlay i) := by
    apply compatible_iff
    have e := SolidaryPaymentHistory.share_differences a.outlay d.amount
    rw [d.covers] at e
    omega
  constructor
  · rintro ⟨cl,d,s,h⟩
    obtain ⟨r,p⟩ := (fit d).mp h
    have e := fun i => (local_band a paid l u i (d.amount i)).mp
      ⟨(s i).1,(s i).2,r i,p i⟩
    exact ⟨cl,fun i => (e i).1,d,fun i => (e i).2⟩
  rintro ⟨cl,r,d,s⟩
  have e := fun i => (local_band a paid l u i (d.amount i)).mpr ⟨r i,s i⟩
  exact ⟨cl,d,fun i => ⟨(e i).1,(e i).2.1⟩,(fit d).mpr
    ⟨fun i => (e i).2.2.1,fun i => (e i).2.2.2⟩⟩

end Obligations.Audit.BookGuarantor
