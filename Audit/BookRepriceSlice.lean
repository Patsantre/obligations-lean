import Audit.BookRepriceBalance
namespace Obligations.Audit.BookReprice
open BookLife BookFill.ChargeTests Surety Surety.Lifecycle Surety.Change Surety.Deadline
open BookFill.Intake.OriginTrace.Capital
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def part (e : Edit) := tranche (facts e)
def loaded (e : Edit) (xs : History) : CaseLoan :=
  { key := "поставка", originalDebtor := "Д", creditor := "К", terms := issued.file.terms
    opened := firstDate, signed := firstDate, tranches := [part e]
    ledger := [⟨some 1,⟨"поставка",5,.principal,300,none⟩⟩,
      ⟨some 1,⟨"поставка",1,.principal,100,none⟩⟩,
      ⟨some 1,⟨"поставка",2,.principal,1000,some "поручительство"⟩⟩]
    endEvent := .debtorLiquidated endDate, filings := xs.map entry }

variable (e : Edit) (xs : History)
theorem load_eq : file (facts e) xs = .ok (loaded e xs) := rfl

def remaining (a b : Nat) : Band :=
  let p := PrincipalParts.mk (b - 1400) ((a - 1400) - (b - 1400))
  let paid := (p.apply 0 .securedFirstByAgreement).remaining
  ⟨b - (paid.apply 0).remaining.secured,b⟩

theorem unchanged (a b : Nat) (hb : 1400 ≤ b) : remaining a b = ⟨1400,b⟩ := by
  simp [remaining,PrincipalParts.apply]
  <;> omega

theorem band : Linked.balance (loaded e xs) 8 endDate (part e) = ⟨1400,protectedFace e⟩ := by
  have bound : 1400 ≤ protectedFace e := by
    rw [(terms e).2]
    have := e.funded
    split <;> omega
  have eq : Linked.balance (loaded e xs) 8 endDate (part e) =
      remaining (view e 7).debtor.principal (protectedFace e) := rfl
  rw [eq,unchanged _ _ bound]

theorem window : (part e).windowAt {} firstDate .absent 7 = ⟨.annual,366⟩ := by
  unfold Tranche.windowAt
  change Deadline.window {} firstDate (view e 7).surety.maturity.clock .absent = _
  unfold view reading
  simp only [show ¬ 7 < (amend e).effectiveOn from by exact Nat.not_lt_of_ge (by decide : 6 ≤ 7),if_false]
  split <;> rfl

theorem dueDate :
    ((view e 7).dueDates none 7).debtor = some 1 ∧
    ((view e 7).dueDates none 7).surety = some 1 := by
  unfold view reading
  simp only [show ¬ 7 < (amend e).effectiveOn from by exact Nat.not_lt_of_ge (by decide : 6 ≤ 7),if_false]
  split <;> exact ⟨rfl,rfl⟩

end Obligations.Audit.BookReprice
