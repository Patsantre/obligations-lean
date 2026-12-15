import Audit.BookVariableEndpoint
namespace Obligations.Audit.BookVariable
open BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Data where
  paid : Nat
  loss : Nat
  received : Nat
  charge : Nat
  fixed : Option Nat

def intervalAt (d : Data) (p : Point) :=
  let lo := max p.attributable (d.loss - (d.paid - d.received))
  let hi := min d.loss (p.attributable + (d.received - p.reimbursed))
  (max lo (d.fixed.getD 0),min hi (d.fixed.getD d.loss))

def allowedAt (d : Data) (xs : List Point) (b : Nat) :=
  (∃ p, scan start xs = some p ∧ p.reimbursed ≤ d.received) ∧
  d.received ≤ d.paid ∧ (∀ value, d.fixed = some value → b = value) ∧
  ∃ f, consistent d.paid d.loss xs f ∧ f d.received = b

def range (d : Data) (xs : List Point) : Option (Nat × Nat) := do
  let p ← scan start xs
  let i := intervalAt d p
  if p.reimbursed ≤ d.received ∧ d.received ≤ d.paid ∧ i.1 ≤ i.2 then some i else none

theorem limits (d : Data) (p : Point) (b : Nat)
    (l : p.reimbursed ≤ d.received) (u : d.received ≤ d.paid) :
    (intervalAt d p).1 ≤ b ∧ b ≤ (intervalAt d p).2 ↔
      (∀ value, d.fixed = some value → b = value) ∧
      step p ⟨d.received,b⟩ ∧ step ⟨d.received,b⟩ ⟨d.paid,d.loss⟩ := by
  cases h : d.fixed <;> simp [intervalAt,h,step] <;> omega

theorem exact_range (d : Data) (xs : List Point) (b : Nat) :
    (∃ i, range d xs = some i ∧ i.1 ≤ b ∧ b ≤ i.2) ↔ allowedAt d xs b := by
  unfold allowedAt range
  cases h : scan start xs with
  | none => simp
  | some p =>
    by_cases time : p.reimbursed ≤ d.received ∧ d.received ≤ d.paid
    · obtain ⟨l,u⟩ := time
      simp only [Option.bind_some,bind,Option.bind,l,u,true_and,if_true,Option.some.injEq,
        exists_eq_left',interpolate xs p _ _ _ _ h l u,← limits d p b l u]
      split <;> simp <;> omega
    · have off : ¬ (p.reimbursed ≤ d.received ∧ d.received ≤ d.paid ∧ (intervalAt d p).1 ≤ (intervalAt d p).2) := fun h => time ⟨h.1,h.2.1⟩
      simp [off]
      intro before after
      exact False.elim (time ⟨before,after⟩)

def amounts (d : Data) (xs : List Point) :=
  (range d xs).map fun i =>
    (((d.loss-i.2 : Nat) : Int) - d.charge, ((d.loss-i.1 : Nat) : Int) - d.charge)
end Obligations.Audit.BookVariable
