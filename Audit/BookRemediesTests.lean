import Audit.BookRemediesTable
import Audit.BookRemediesRevision
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

def notice₁ : Notice Goods := ⟨.creditor,.repairFree,true⟩
def notice₂ : Notice Goods := ⟨.creditor,.reducePrice,true⟩

theorem bad_sequence :
    required .defective [⟨.debtor,.reducePrice,true⟩,⟨.creditor,.reimburseRepair,false⟩,
      ⟨.creditor,.deliver,true⟩] = none := by decide

theorem different_orders :
    required .defective [notice₁,notice₂] = some .repairFree ∧
    required .defective [notice₂,notice₁] = some .reducePrice ∧
    first remedies [notice₁,notice₂] ≠ first remedies [notice₂,notice₁] := by decide

theorem no_double (ns : List (Notice Goods)) (a b : Goods) (ne : a ≠ b) :
    ¬ (required .defective ns = some a ∧ required .defective ns = some b) :=
  fun h => ne (Option.some.inj (h.1.symm.trans h.2))

theorem debtor_default :
    holder none = .debtor ∧ holder (some (.contract,.thirdParty)) = .thirdParty ∧
      holder (some (.otherAct,.creditor)) = .creditor := by decide

theorem unpaid_delay (loss : Nat) :
    let f : File := ⟨true,.debtor,.perform .redo,true,loss,0⟩
    (account f).accept = true ∧ (account f).lossDue = some loss ∧
      (account f).credited = 0 := by
  intro f
  have h : offered f := (redo_exact _).mpr ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨(account_exact _).mpr h,(conserved _ h).1,(conserved _ h).2.1.trans (Nat.zero_min _)⟩

theorem partial_compensation :
    let f : File := ⟨true,.debtor,.perform .redo,true,120,40⟩
    (account f).lossDue = some 80 ∧ (account f).credited = 40 := by decide

theorem bad_redirect (loss paid : Nat) :
    let f : File := ⟨true,.creditor,.perform .redo,true,loss,paid⟩
    (account f).accept = false ∧ (account f).lossDue = none ∧ ¬ demand f (.perform .redo) :=
  ⟨rfl,rfl,never_compel _⟩

end Obligations.Audit.BookRemedies
