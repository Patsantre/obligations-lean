import Audit.SettlementReadings
import Audit.SettlementBook
import Audit.SettlementSearchTests

namespace Obligations.Audit.SettlementBookTests
open Consistency Composition SettlementBook SettlementSearchTests SettlementPaths

inductive Claim where
  | fine | filing | loss | liability
  deriving DecidableEq

def all := [Claim.fine,.filing,.loss,.liability]
theorem roster : Roster all := by intro i; cases i <;> rfl

def records : Claim → SettlementReview.Record
  | .fine => penny
  | .filing => filed
  | .loss => losses
  | .liability => charge

def amounts (fine : Option Nat) (liability : Nat) : Claim → Option Nat
  | .fine => fine
  | .filing => some 7
  | .loss => some 2
  | .liability => some liability

def book : List (Entry Claim) :=
  [⟨.fine,1,1⟩,⟨.filing,2,3⟩,⟨.loss,3,3⟩,⟨.liability,4,10⟩,⟨.filing,2,3⟩]

def collision : List (Entry Claim) := ⟨.loss,2,3⟩ :: book

theorem figures :
    bank book = 17 ∧ all.map (cash book) = [1,3,3,10] ∧
    sum (cash collision) all = 20 ∧ bank collision = 17 ∧
    (∀ i, SettlementSeries.check (docs collision i) = true) ∧ check collision = false :=
  ⟨rfl,rfl,rfl,rfl,by intro i; cases i <;> rfl,rfl⟩

theorem tests :
    audit records all book (amounts none 50) date = true ∧
    audit records all book (amounts none 90) date = true ∧
    audit records all book (amounts none 70) date = false ∧
    audit records all book (amounts (some 0) 50) date = false ∧
    audit records all collision (amounts none 50) date = false ∧
    check (⟨Claim.filing,2,4⟩ :: book) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem combined :
    (∃ o, Witness (model records all book (amounts none 50)) date o) ∧
    (∃ o, Witness (model records all book (amounts none 90)) date o) ∧
    (∀ n, ¬ ∃ o, Witness (model records all collision n) date o) := by
  refine ⟨((audit_iff _ _ _ _ roster date).mp tests.1).2,
    ((audit_iff _ _ _ _ roster date).mp tests.2.1).2,?_⟩
  rintro n ⟨o,w⟩
  have clean := ((assemble records all collision n roster date o).mp w).1
  have eq := (check_iff collision).mpr clean
  rw [figures.2.2.2.2.2] at eq
  contradiction

theorem separate :
    audit (SettlementReadings.records records .bookGap) all book (amounts none 50) date = true ∧
    audit (SettlementReadings.records records .bookGap) all book (amounts (some 1) 50) date = false ∧
    audit (SettlementReadings.records records .keepMinimum) all book (amounts none 50) date = false ∧
    audit (SettlementReadings.records records .keepMinimum) all book (amounts (some 1) 50) date = true :=
  ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SettlementBookTests
