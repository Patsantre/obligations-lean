import Audit.BookSharedRangeInput
namespace Obligations.Audit.BookSharedRange
open BookBeneficiary BookVariable
open BookSharedHistory (pool)
set_option maxHeartbeats 1500000

def summary (d : Data) (ls : List (List Point)) :=
  (allowedRange d ls).map fun i =>
    (((d.loss-i.2 : Nat) : Int)-d.charge, ((d.loss-i.1 : Nat) : Int)-d.charge)

theorem endpoints (d : Data) (ls : List (List Point)) (i : Nat × Nat)
    (ok : allowedRange d ls = some i) : i.1 ≤ i.2 ∧ i.2 ≤ d.loss := by
  have le : i.1 ≤ i.2 := by
    unfold allowedRange at ok
    split at ok
    · cases h : rangeAt d.paid d.loss (pool ls) d.received with
      | none => simp [h] at ok
      | some x =>
        rw [h] at ok
        change restrictRange d.fixed x = some i at ok
        simp [restrictRange] at ok
        obtain ⟨le,rfl⟩ := ok
        exact le
    contradiction
  obtain ⟨_,u,_,f,⟨a,r,_⟩,e⟩ := (exact d ls i.2).mp ⟨i,ok,le,Nat.le_refl _⟩
  have h : f d.paid = d.loss := r ⟨d.paid,d.loss⟩ (by simp [anchors])
  have := a d.received d.paid
  exact ⟨le,by omega⟩

theorem signed (d : Data) (ls : List (List Point)) (v : Int) :
    (∃ i, summary d ls = some i ∧ i.1 ≤ v ∧ v ≤ i.2) ↔
      ∃ b, history d ls b ∧ ((d.loss-b : Nat) : Int) - d.charge = v := by
  simp only [← exact,summary,contains]
  cases h : allowedRange d ls with
  | none => simp
  | some i =>
    obtain ⟨l,u⟩ := endpoints _ _ _ h
    simp
    constructor
    · intro ok
      have hcast := Int.toNat_of_nonneg (show 0 ≤ (d.loss : Int) - d.charge - v by omega)
      exact ⟨((d.loss : Int) - d.charge - v).toNat,by omega,by omega⟩
    rintro ⟨b,_,_⟩
    omega

theorem single (d : Data) (xs : List Point) (v : Int) :
    (∃ i, summary d [xs] = some i ∧ i.1 ≤ v ∧ v ≤ i.2) ↔
      ∃ i, amounts d xs = some i ∧ i.1 ≤ v ∧ v ≤ i.2 := by
  rw [signed,exact_amounts]
  simp [history,pool,allowedAt,ordered,List.bind]

end Obligations.Audit.BookSharedRange
