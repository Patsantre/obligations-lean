import Audit.RecourseAllocation

namespace Obligations.Audit.OrdinaryRecourseTable
open Consistency PluralObligation Recourse RecourseAllocation SolidaryPaymentHistory
open RecourseAllocation.Reimbursement

/-- Размер требования до возмещений в обычном полном регрессе. -/
def gross (shares : Division n face) (payer i j : Fin n) :=
  if i = payer ∧ j ≠ payer then shares.amount j else 0

private theorem only_one (x : Fin n → Nat) (i j : Fin n) (diff : j ≠ i)
    (all : sumMembers n x = x i) : x j = 0 := by
  let cleared := fun k => if k = i then 0 else x k
  have rest := replaced_sum i x 0
  have bound := at_most_sum cleared j
  change sumMembers n cleared + x i = 0 + sumMembers n x at rest
  dsimp only [cleared] at rest
  simp [cleared,diff] at bound
  omega

theorem unique_table (a : Assessment (RecourseAllocation.File n) Unit) (payer : Fin n)
    (paid : (PluralConsistency.ledger a.history.toHistory a.cut).attributed payer = a.history.face)
    (t : Table n) (w : Composition.Witness (RecourseAllocation.model n) a t) :
    t.amount = gross a.history.shares payer ∧ ∀ j, t.spare j = 0 := by
  let b := PluralConsistency.ledger a.history.toHistory a.cut
  obtain ⟨p,hp,hs⟩ := w.1
  obtain ⟨tot,face⟩ := ledger_totals a.history.toHistory a.cut
  change sumMembers n b.attributed = b.received at tot
  change b.received + b.remaining = a.history.face at face
  change b.attributed payer = a.history.face at paid
  have bound := at_most_sum b.attributed payer
  have otherCredit (i : Fin n) (diff : i ≠ payer) : b.attributed i = 0 :=
    only_one b.attributed payer i diff (by omega)
  have spareSum := (allocations_for_history ..).2 p
  change sumMembers n p.spare = b.remaining at spareSum
  have spare (j : Fin n) : p.spare j = 0 := by
    have le := at_most_sum p.spare j
    omega
  have zero (i j : Fin n) (diff : i ≠ payer) : p.amount i j = 0 := by
    have row := (p.cell_bounds i j).1
    change p.amount i j ≤ b.attributed i - a.history.shares.amount i at row
    simpa [otherCredit i diff] using row
  refine ⟨?_,fun j => hs ▸ spare j⟩
  rw [hp]
  funext i j
  by_cases eq : i = payer
  · subst i
    have col := p.columns j
    change sumMembers n (fun k => p.amount k j) + p.spare j = a.history.shares.amount j - b.attributed j at col
    have sum := replaced_sum payer (fun _ => 0) (p.amount payer j)
    have one : (fun k => if k = payer then p.amount payer j else 0) = (fun k => p.amount k j) := by
      funext k
      by_cases h : k = payer <;> simp [h,zero]
    rw [one,sumConstant] at sum
    rw [spare] at col
    by_cases self : j = payer
    · subst j
      have within := at_most_sum a.history.shares.amount payer
      rw [a.history.shares.covers] at within
      simp [gross]
      omega
    · rw [otherCredit j self] at col
      simp [gross,self]
      omega
  · simp [gross,eq,zero i j eq]

theorem journals_exact (a : Assessment (RecourseAllocation.File n) Unit) (payer : Fin n)
    (ok : (RecourseAllocation.model n).admissible a)
    (paid : (PluralConsistency.ledger a.history.toHistory a.cut).attributed payer = a.history.face)
    (refunds : List (Transfer n n)) :
    (∃ t, Composition.Witness (RecourseAllocation.model n) a t ∧
      ∀ i j, atCut refunds a.cut i j ≤ t.amount i j) ↔
      ∀ i j, atCut refunds a.cut i j ≤ gross a.history.shares payer i j := by
  constructor
  · rintro ⟨t,w,fits⟩
    rwa [← (unique_table a payer paid t w).1]
  · intro fits
    obtain ⟨t,w⟩ := allocation_joint a ok
    exact ⟨t,w,(unique_table a payer paid t w).1.symm ▸ fits⟩

/-- Книга требований и таблица распределения читают общий внешний журнал,
доли и внутренние переводы. Обычный регресс определён для каждого адресата. -/
theorem ordinary_balances (a : Assessment (SolidaryPaymentHistory.History P n face) Unit)
    (w : Composition.Witness pairModel a o) (ordinary : a.history.recovery = .ordinary)
    (refunds : List (Transfer n n)) (records : ∀ j, a.history.reimbursed j = atCut refunds a.cut a.history.payer j)
    (t : Table n) (table : Composition.Witness (RecourseAllocation.model n)
      ⟨⟨outside a.history,a.history.shares⟩,a.cut,a.knownThrough,()⟩ t) (j : Fin n) :
    o.2.internalBalance j = some (t.amount a.history.payer j - atCut refunds a.cut a.history.payer j) := by
  let file : Assessment (RecourseAllocation.File n) Unit :=
    ⟨⟨outside a.history,a.history.shares⟩,a.cut,a.knownThrough,()⟩
  have parts := (Composition.witness_iff ..).mp w
  have paid := parts.2.2.2.2.1
  have exactTable := (unique_table file a.history.payer paid t table).1
  have value := parts.2.1.1.2.2.2.1 j
  rw [RecourseConsistency.scheduled_eq] at value
  change o.2.internalBalance j = (a.history.recovery.gross j).map (fun v => v - a.history.reimbursed j) at value
  rw [ordinary,records] at value
  rw [exactTable]
  by_cases self : j = a.history.payer <;> simpa [gross,Recovery.gross,self,file] using value

private def shares := Division.equal 3 30
private def fitsShares (events : List (Transfer 3 3)) := decide
  (∀ i j, atCut events ⟨1,0⟩ i j ≤ gross shares 0 i j)

example : fitsShares [⟨0,1,25,⟨1,0⟩⟩,⟨0,2,30,⟨1,0⟩⟩] = true ∧
    fitsShares [⟨0,1,25,⟨1,0⟩⟩,⟨0,1,6,⟨1,0⟩⟩] = false ∧
    fitsShares [⟨2,1,1,⟨1,0⟩⟩] = false := by decide

end Obligations.Audit.OrdinaryRecourseTable
