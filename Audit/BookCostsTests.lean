import Audit.BookCostsBalance
namespace Obligations.Audit.BookCosts
open ClaimTransfer PluralObligation

open ClaimTransferExamples (lease)

theorem both (xs : List Expense) (old next : Nat) :
    let a := ledger (rises xs) old next
    let b := ledger (net xs) old next
    (a.solidary.remaining = b.solidary.remaining ∧ a.excess = b.excess) ↔
      savings xs = 0 ∨ rises xs = 0 := by
  dsimp only
  rw [(balance _).1,(balance _).1]
  simp only [ledger,CostBalance.excess]
  have := gap xs
  omega

def costs (personal later : Bool) (x y : Expense) (old next : Nat) : Costs String String :=
  { currency := "RUB", debtorIsIndividual := personal, applyPlenum18 := later
    fromOldAtOpening := old, fromNewAtOpening := next
    entries := [⟨lease.proposal.id,"A",⟨9,1⟩,.incurred lease.claim.debtor "RUB" x.actual x.ordinary true true⟩,
                ⟨lease.proposal.id,"B",⟨9,2⟩,.incurred lease.claim.debtor "RUB" y.actual y.ordinary true true⟩] }

def report (person later : Bool) (old next : Nat) :=
  ((costs person later ⟨80,20⟩ ⟨10,40⟩ old next).atTime lease ⟨10,0⟩).map
    fun b => (b.basis,b.necessaryIncrease,b.solidary.remaining,b.excess)

set_option maxRecDepth 8192
theorem book : report true false 10 5 = .ok (.article382,60,45,0) := by rfl
theorem over : report true false 40 30 = .ok (.article382,60,0,10) := by rfl
theorem readings : report false false 10 5 = .ok (.outsideParagraph,0,0,0) ∧
    report false true 10 5 = .ok (.plenum18,60,45,0) := by constructor <;> rfl

end Obligations.Audit.BookCosts
