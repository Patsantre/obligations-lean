import Audit.BookVariableTests
namespace Obligations.Audit.BookRaw
open BookVariable BookBeneficiary
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def totals (loss : Nat) (reported : Option Shares) : Bool :=
  match reported with
  | none => true
  | some s => decide (s.bank + s.principal = loss ∧ s.surety = 0)

def checked (paid loss received charge : Nat) (s : Option Shares) (xs : List Point) :=
  if totals loss s then
    amounts ⟨paid,loss,received,charge,s.map (·.principal)⟩ xs
  else none

theorem bound (d : Data) (xs : List Point) (valid : BookVariable.admissible d xs) :
    d.loss ≤ d.paid := by
  obtain ⟨p,h,_,_,e,_⟩ := valid
  have first := ((chain _ _ _ h).2.1 start (by simp)).2
  have last := trans _ _ _ first e
  simp [step,start] at last
  omega

variable {P : Type} [DecidableEq P] (l : BookBank.Ledger P)
    (v : IndependentGuarantee.GuarantorLiability.Award String P)
    (loss : Nat) (s : Option Shares) (xs : List Point)

theorem arithmetic (ok : BookVariable.admissible (data l v loss s) xs) (eq : totals loss s = true) :
    ∀ z, s = some z → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss z := by
  intro z hz
  subst s
  obtain ⟨b,_,u,pin,f,⟨_,_,alloc⟩,atN⟩ := (exists_iff ..).mpr ok
  have n := alloc _ u
  rw [atN,GuaranteeLossConsistency.allocation_proved] at n
  have e : b = z.principal := pin _ rfl
  simp [totals] at eq
  have identity : z = assigned loss b := by
    cases z
    simp [assigned] at *
    omega
  change GuaranteeLossConsistency.feasible (BookBank.pockets l) loss (assigned loss b) at n
  rw [identity]
  exact n

theorem total_of (h : ∀ z, s = some z → GuaranteeLossConsistency.feasible (BookBank.pockets l) loss z) :
    totals loss s = true := by
  cases s with
  | none => rfl
  | some z =>
    have total := (h z rfl).1
    have zero : z.surety ≤ 0 := (h z rfl).2.2.2
    simp [totals,Shares.total] at *
    omega

theorem computed :
    (∃ i, checked l.contract.paid loss (BookBank.reimburse l) v.grossLiability s xs = some i) ↔
      BookVariable.admissible (data l v loss s) xs ∧ totals loss s = true := by
  unfold checked
  split
  · next h => rw [and_iff_left h]; exact available _ _
  · next h => simp [h]
end Obligations.Audit.BookRaw
