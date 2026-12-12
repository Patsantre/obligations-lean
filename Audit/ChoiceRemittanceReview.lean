import Audit.ChoiceReceiptTurnover

namespace Obligations.Audit.ChoiceRemittanceReview
open ClaimTransfer ChoiceBalanceTransfer ChoiceFormerReceipt Consistency
open FormerCreditorPayment (Remittance remit sent)

variable [DecidableEq K] [DecidableEq P]
variable (a : Assessment (ChoiceOfferFamily.File P A) Unit) (d : Deal K P) (r : Receipt K P)

def replay (n : Nat) (rs : List (Remittance K)) := do
  let f := journal a d r n
  let before ← f.atTime r.time
  let last ← remit f r.id before rs
  return last.discharged

/-- Which resolved protection decisions fit the independently observed
discharge and remittance total, for a known assigned share and receipt. -/
def candidates (assigned cash forwarded observed : Nat) :=
  [false,true].filter fun (permitted : Bool) =>
    let part := min assigned cash
    decide (forwarded ≤ (if permitted then part else cash)) &&
      decide (observed = (if permitted then part else min forwarded assigned))

theorem candidates_exact (n : Nat) (pos : 0 < n) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (b : Bool) (notice : protection a d r = .ok b) (rs : List (Remittance K)) (observed : Nat) :
    b ∈ candidates (min d.amount n) r.cash (sent rs) observed ↔ replay a d r n rs = .ok observed := by
  obtain ⟨s,initial,possible,balance⟩ := ChoiceReceiptTurnover.remittance a d r n pos ok ordinary cash
    later b notice .all rs []
  let f := journal a d r n
  have feasible : (∃ last, remit f r.id s rs = .ok last) ↔ _ := possible
  have formula (last) (h : remit f r.id s rs = .ok last) := (balance last h).1
  have member : b ∈ [false,true] := by cases b <;> simp
  simp only [candidates,List.mem_filter,member,true_and,Bool.and_eq_true,decide_eq_true_eq]
  simp only [replay,initial,bind,Except.bind,pure,Except.pure]
  constructor
  · rintro ⟨fits,predicted⟩
    obtain ⟨last,h⟩ := feasible.mpr fits
    change remit (journal a d r n) r.id s rs = .ok last at h
    rw [h]
    exact congrArg Except.ok ((formula last h).trans predicted.symm)
  · intro h
    cases run : remit (journal a d r n) r.id s rs with
    | error err => simp [run] at h
    | ok last =>
      simp only [run,Except.ok.injEq] at h
      exact ⟨feasible.mp ⟨last,run⟩,h.symm.trans (formula last run)⟩

/-- Both explanations survive exactly at one value of the amount forwarded
and one value of the observed discharge. -/
theorem ambiguous_iff (assigned cash forwarded observed : Nat) :
    (false ∈ candidates assigned cash forwarded observed ∧ true ∈ candidates assigned cash forwarded observed) ↔
      forwarded = min assigned cash ∧ observed = forwarded := by
  simp [candidates,List.mem_filter]
  omega

/-- Test every earlier direction. Each positive row records the principal
before assignment as well as the explanations of the final discharge.
An unresolved earlier posting is preserved. -/
def review (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (rs : List (Remittance K)) (observed : Nat) :=
  (ChoiceDirectionBalance.balanceCases (ChoiceOfferCredit.payment a received other) facts).map fun row =>
    row.map fun n => (n,if n = 0 then [] else candidates (min d.amount n) r.cash (sent rs) observed)

theorem review_exact (valid : ChoiceOfferFamily.domain a) (ok : ready a d) (ordinary : d.character = .ordinary)
    (cash : r.cash ≠ 0) (later : d.effective.before r.time = true)
    (received : Bool) (other : Nat) (facts : PaymentDirectionConsistency.Facts)
    (rs : List (Remittance K)) (n observed : Nat) (b : Bool) (notice : protection a d r = .ok b) :
    (∃ statuses, Except.ok (n,statuses) ∈ review a d r received other facts rs observed ∧ b ∈ statuses) ↔
      0 < n ∧ ChoiceDirectionBalance.reachable a received other facts n ∧
        replay a d r n rs = .ok observed := by
  constructor
  · rintro ⟨statuses,membership,hb⟩
    obtain ⟨prior,member,equal⟩ := List.mem_map.mp membership
    cases prior with
    | error err => contradiction
    | ok x =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj equal)
      by_cases zero : x = 0
      · simp [zero] at hb
      · have pos : 0 < x := by omega
        simp only [zero,if_false] at hb
        exact ⟨pos,(ChoiceDirectionBalance.cases_reachable a valid received other facts x).mp member,
          (candidates_exact a d r x pos ok ordinary cash later b notice rs observed).mp hb⟩
  · rintro ⟨pos,live,posted⟩
    have mem := (ChoiceDirectionBalance.cases_reachable a valid received other facts n).mpr live
    refine ⟨_,List.mem_map.mpr ⟨.ok n,mem,rfl⟩,?_⟩
    simp only [Nat.ne_of_gt pos,if_false]
    exact (candidates_exact a d r n pos ok ordinary cash later b notice rs observed).mpr posted

example : candidates 50 30 12 30 = [true] ∧ candidates 50 30 12 12 = [false] ∧
    candidates 50 30 30 30 = [false,true] ∧ candidates 50 30 12 20 = [] ∧
    candidates 20 30 25 20 = [false] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ChoiceRemittanceReview
