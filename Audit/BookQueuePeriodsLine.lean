import Audit.BookQueuePeriodsParts
import Audit.BookQueuePeriodsOrders
namespace Obligations.Audit.BookQueuePeriods
open BookLivingRegister PaymentComponents PaymentAllocation MaintenanceConsistency MaintenancePayments
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Line := Result (Option (Nat × Debt))

def line (f : Dossier) (o : Priority) (s : Side) (d : Nat) : Line :=
  match (observed f d).journal with
  | .pending e => .pending e
  | .known l =>
    if d < (f.award.period s).dueDay then .known none else
    match gross f.award s with
    | .pending e => .pending e
    | .known n =>
      let c := (f.award.period s).collectionCosts
      .known (some (c,((debt c n).settle (credit l s) o).remaining))

def dueAt (v : Snapshot) : Side → Result Nat
  | .first => v.first
  | .second => v.second

theorem realized (f : Dossier) (s : Side) (d : Nat) (l : Ledger) (n : Nat)
    (posted : (observed f d).journal = .known l)
    (active : (f.award.period s).dueDay ≤ d) (amount : gross f.award s = .known n) :
    let c := (f.award.period s).collectionCosts
    let p := credit l s
    p ≤ c+n ∧ dueAt (observed f d) s = .known (n-(p-c)) := by
  have k : f.award.ledgerThrough f.transfers d = .ok l :=
    ((readExact ..).mpr posted.symm).symm
  have le := journal _ _ _ _ k s
  simp only [capacity,if_neg (Nat.not_lt_of_ge active),amount] at le
  refine ⟨le,?_⟩
  have eq : dueAt (observed f d) s = tag (due f d s) := by cases s <;> rfl
  rw [eq]
  cases g : MaintenanceIndexation.installmentAmount f.award.purpose f.award.initialAmount
      (f.award.period s).method (f.award.period s).amountByTerms (f.award.period s).rounding <;>
    simp [gross,g,Except.mapError,tag] at amount
  subst n
  simp [due,k,principal,Nat.not_lt_of_ge active,g,bind,Except.bind,Except.mapError,Except.map,tag]
  cases s <;> rfl

def proper (f : Dossier) (o : Priority) (s : Side) (d : Nat) (y : Line) :=
  y = line f o s d ∧
  ∀ l n, (observed f d).journal = .known l → (f.award.period s).dueDay ≤ d →
    gross f.award s = .known n →
    let c := (f.award.period s).collectionCosts
    let p := credit l s
    ∃ b : Debt, y = .known (some (c,b)) ∧ b.total+p = c+n ∧
      ∃ t, dueAt (observed f d) s = .known t ∧ b.principal ≤ t ∧
        (b.principal ≠ t ↔ PerformanceCostConsistency.earlier (debt c n) o .principal = 0 ∧
          0 < c ∧ 0 < n ∧ 0 < p ∧ p < c+n)

theorem properExact (f : Dossier) (o : Priority) (s : Side) (d : Nat) (y : Line) :
    proper f o s d y ↔ y = line f o s d := by
  refine ⟨And.left,?_⟩
  rintro rfl
  refine ⟨rfl,?_⟩
  intro l n k u g
  obtain ⟨le,h⟩ := realized f s d l n k u g
  obtain ⟨e,b,t⟩ := partsExact _ _ _ o le
  exact ⟨_,by simp only [line,k,if_neg (Nat.not_lt_of_ge u),g],e,_,h,b,t⟩

end Obligations.Audit.BookQueuePeriods
