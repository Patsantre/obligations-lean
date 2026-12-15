import Audit.BookSecondaryBound
namespace Obligations.Audit.BookSecondary
open Subsidiary
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def remainder (debt a b overlap : Nat) := debt - (a+b-overlap)

theorem overlap (debt a b left : Nat) :
    (∃ o, o ≤ min a b ∧ remainder debt a b o = left) ↔
      debt-(a+b) ≤ left ∧ left ≤ debt-max a b := by
  unfold remainder
  constructor
  · rintro ⟨o,h,e⟩; omega
  intro h
  by_cases z : left = 0
  · exact ⟨0,by omega,by omega⟩
  exact ⟨a+b+left-debt,by omega,by omega⟩

theorem same (debt a b : Nat) :
    remainder debt a b 0 = remainder debt a b (min a b) ↔
      min a b = 0 ∨ debt ≤ max a b := by
  unfold remainder; omega

def file (a b : Nat) (shared : Bool) : Case Nat String :=
  let loan := SecurityExamples.loan
  let r : Ref Nat String := ⟨loan.id,71,1,loan.creditor,loan.debtor,"поручитель"⟩
  let evidence := ClaimTransfer.Statutory.Evidence.decided true ⟨11,0⟩
  let bank := fun id pool n => Access.mk r pool ⟨11,0⟩ ⟨23,0⟩ ⟨11,0⟩ (.account id n n evidence)
  {ledger := ⟨r,loan,⟨31,0⟩,[]⟩,basis := .contract r.basis,applies := evidence,effective := ⟨1,0⟩,
   calls := [⟨r,1,r.creditor,r.principal,⟨11,9⟩,⟨11,9⟩,0,300000,some ⟨13,12⟩⟩],
   answers := [⟨r,1,r.principal,r.creditor,⟨12,10⟩,⟨12,10⟩,⟨0,300000⟩,true⟩],
   access := [bank 1 1 a,bank 2 (if shared then 1 else 2) b],completeThrough := ⟨31,0⟩}

def read (a b : Nat) (shared : Bool) :=
  ((file a b shared).position ⟨12,24⟩ ⟨31,0⟩).map Position.againstAdditional

theorem sources : read 30000 50000 false = .ok 220000 ∧ read 30000 50000 true = .ok 250000 := by
  constructor <;> rfl

end Obligations.Audit.BookSecondary
