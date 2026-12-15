import Audit.BookAccessoryPool
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

/-- Each amount is an additional established loss eligible for a draw. -/
structure Running where
  held : Nat
  used : Nat
  outstanding : Nat
  deriving DecidableEq

def debit (r : Running) (loss : Nat) : Running :=
  let step := draw r.held loss
  ⟨step.heldAfter,r.used + step.credited,r.outstanding + step.debtAfter⟩

def ledger (fund : Nat) (xs : List Nat) := xs.foldl debit ⟨fund,0,0⟩

def losses (xs : List Nat) := xs.foldr (· + ·) 0

theorem series (xs : List Nat) (r : Running) :
    let a := xs.foldl debit r
    a.held = r.held - losses xs ∧ a.used = r.used + min r.held (losses xs) ∧
    a.outstanding = r.outstanding + (losses xs - r.held) := by
  induction xs generalizing r with
  | nil => simp [losses]
  | cons x xs ih =>
    have e := ih (debit r x)
    simp only [List.foldl_cons,losses,List.foldr,debit,draw] at e ⊢
    omega

theorem totals (fund : Nat) (xs : List Nat) :
    ledger fund xs = ⟨fund - losses xs,min fund (losses xs),losses xs - fund⟩ := by
  have e := series xs ⟨fund,0,0⟩
  simp only [Nat.zero_add] at e
  unfold ledger
  rw [← e.1,← e.2.1,← e.2.2]

variable (r : RepairNovation P W)
def available := if r.carryDeposit then r.deposit else 0

structure Final where
  credited : Nat
  refund : Nat
  damages : Nat
  deriving DecidableEq

def close (xs : List Nat) : Final :=
  let a := ledger (available r) xs
  ⟨a.used,a.held + (r.deposit - available r),a.outstanding⟩

theorem conserved (xs : List Nat) :
    let out := close r xs
    out.credited + out.refund = r.deposit ∧
    out.credited + out.damages = losses xs := by
  simp only [close,totals]
  unfold available
  split <;> omega

theorem closing (xs : List Nat) (day : Nat) (now : r.effectiveOn ≤ day) :
    let a := r.accounts day (.endedWithLoss (losses xs))
    a.rentClaim = none ∧ a.repairDuty = none ∧ a.held = 0 ∧
    a.creditedToLoss = (close r xs).credited ∧ a.refundable = (close r xs).refund ∧
    a.lossClaim = Money.paymentDuty r.tenant r.landlord id (close r xs).damages := by
  cases h : r.carryDeposit <;>
    simp [RepairNovation.accounts,Nat.not_lt_of_ge now,h,close,totals,available,draw]
  constructor
  · omega
  rw [show losses xs - min r.deposit (losses xs) = losses xs - r.deposit by omega]

theorem accepting_after_loss (xs : List Nat) (day : Nat) (now : r.effectiveOn ≤ day) :
    (r.accounts day .accepted).refundable = (close r xs).refund ↔
      r.carryDeposit = false ∨ r.deposit = 0 ∨ losses xs = 0 := by
  have e := (conserved r xs).1
  cases h : r.carryDeposit <;>
    simp [RepairNovation.accounts,Nat.not_lt_of_ge now,h,close,totals,available] at e ⊢ <;> omega

end Obligations.Audit.BookAccessory
