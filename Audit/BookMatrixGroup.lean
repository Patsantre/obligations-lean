import Audit.BookMatrixMembers
import Audit.BookStartTests
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Case where
  count : Nat
  multiple : 2 ≤ count
  creditors : Division count 50
  payments : Matrix 2 count

def admitted (s : Case) :=
  debits s.payments 0 = 25 ∧ debits s.payments 1 = 0 ∧
  ∀ j, receipts s.payments j ≤ s.creditors.amount j

def paired (s : Case) :=
  ∃ x, fits (fun _ => 25) s.creditors.amount s.payments x ∧ debits x = y .shares ∧
    ∀ z, fits (fun _ => 25) s.creditors.amount s.payments z → z = x

theorem values (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y) :
    (y .shares) 0 = 0 ∧ (y .shares) 1 = 25 := by
  have g := (h .shares).1.2
  exact ⟨(g 0).trans rfl,(g 1).trans rfl⟩

theorem paired_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (s : Case) : paired y s ↔ admitted s := by
  obtain ⟨u,v⟩ := values y h
  let r : Vector 2 := fun _ => 25
  let c := s.creditors.amount
  let p := s.payments
  have eq : sumMembers 2 r = sumMembers s.count c := s.creditors.covers.symm
  constructor
  · rintro ⟨x,plan,obs,_⟩
    obtain ⟨cap,rows,_⟩ := (remainder r c p x).mp plan
    have e : debits x = net r (debits p) := funext rows
    rw [obs] at e
    rw [e] at u v
    have upper := cap.1 0
    simp only [net,r] at u v upper
    change debits p 0 = 25 ∧ debits p 1 = 0 ∧ _
    exact ⟨by omega,by omega,cap.2⟩
  rintro ⟨a,b,cap⟩
  have row : ∀ i, debits p i ≤ r i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_of_eq a
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact Nat.le_trans (Nat.le_of_eq b) (Nat.zero_le _)
  have netRow : net r (debits p) = (y .shares : Vector 2) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [net,p,a,r,u]
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    change 25 - debits s.payments 1 = (y .shares) 1
    rw [b,v]
  have conc : concentrated (net r (debits p)) := by
    rw [netRow]
    intro i
    refine Fin.cases (.inl u) (fun j => ?_) i
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact .inr (v.trans (shares_test y h).2.1.symm)
  obtain ⟨x,plan⟩ := (posting_iff r c p).mpr ⟨eq,row,cap⟩
  have real := ((remainder ..).mp plan).2
  exact ⟨x,plan,(funext real.1).trans netRow,fun z hz =>
    (unique_plan _ _ (same_remaining r c p eq ⟨row,cap⟩)).mpr (.inl conc)
      _ _ ((remainder ..).mp hz).2 real⟩

end Obligations.Audit.BookMatrix
