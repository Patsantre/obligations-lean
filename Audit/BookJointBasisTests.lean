import Audit.BookJointBasisTable
namespace Obligations.Audit.BookJointBasis
open PluralObligation
variable {n m : Nat}

def ordinary : Side Fact := ⟨some false,some false,some false,none⟩
def legal : Side Fact := { ordinary with statute := some true }
def agreed : Side Fact := { ordinary with clause := some true }
def trade (e : Fact) : Side Fact := { ordinary with business := some true, exception := e }

theorem camper (a b : Regime) :
    possible ⟨some true,ordinary,ordinary⟩ a b ↔ a = .solidary ∧ b = .solidary :=
  whole_only ⟨some true,ordinary,ordinary⟩ rfl a b

theorem uncertain_object (a b : Regime) :
    possible ⟨none,ordinary,ordinary⟩ a b ↔ a = b := by
  rw [attainable]
  cases a <;> cases b <;> decide

theorem brothers :
    (grounds false (expand ordinary false)).regime = .several ∧
    (grounds false (expand agreed false)).regime = .solidary := by decide

theorem directors_and_leasing :
    (grounds false (expand legal false)).regime = .solidary ∧
    debtorExposure (grounds false (expand legal false)) 2 50 none = some .solidaryDebtors ∧
    creditorExposure (grounds false (expand legal false)) 2 50 none = some .solidaryCreditors :=
  ⟨rfl,rfl,rfl⟩

theorem exception_open (a b : Regime) :
    possible ⟨some false,trade none,trade none⟩ a b := by
  rw [attainable]
  cases a <;> cases b <;> decide

theorem exception_scope (a b : Regime) :
    possible ⟨some false,trade (some true),trade (some false)⟩ a b ↔
      a = .several ∧ b = .solidary := by
  rw [attainable]
  cases a <;> cases b <;> decide

theorem independent (v : Side Bool) (w : Bool)
    (h : w = true ∨ v.statute = true ∨ v.clause = true) :
    (grounds w {v with exception := true}).regime = .solidary := by
  rw [bases]
  rcases h with x|x|x
  · exact .inl x
  · exact .inr (.inl x)
  exact .inr (.inr (.inl x))

end Obligations.Audit.BookJointBasis
