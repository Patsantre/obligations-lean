import Audit.BookLossShareTests
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

variable (t : Terms n) (ds : List (Demand n)) (day : Nat)

def active (i : Fin n) := ∃ d ∈ ds, d.effectiveBy t day = true ∧ d.claimant = i

def cutoff (t : Terms n) (day : Nat) : List (Demand n) → Nat
  | [] => day
  | d :: xs => if d.effectiveBy t day then
      min (d.delivery.day.getD day) (cutoff t day xs) else cutoff t day xs

def firstRoute := direction t ds (cutoff t day ds)

theorem effective (d : Demand n) :
    d.effectiveBy t day = true ↔ ∃ k, d.delivery.day = some k ∧ k ≤ day ∧
      t.dueDay ≤ k ∧ t.deferredUntil d.claimant ≤ k ∧ d.otherwiseEffective = true := by
  unfold Demand.effectiveBy
  cases d.delivery.day <;> simp [Terms.dueFor,Nat.max_le,and_assoc]

theorem grows {a b : Nat} (h : a ≤ b) (i : Fin n) :
    active t ds a i → active t ds b i := by
  rintro ⟨d,m,e,c⟩
  obtain ⟨k,v,q,r⟩ := (effective t a d).mp e
  exact ⟨d,m,(effective t b d).mpr ⟨k,v,Nat.le_trans q h,r⟩,c⟩

theorem limit : cutoff t day ds ≤ day := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih => rw [cutoff]; split <;> omega

theorem before (k : Nat) (h : k ≤ day) :
    cutoff t day ds ≤ k ↔ day = k ∨ ∃ i, active t ds k i := by
  have aux : (∃ i, active t ds k i) ↔ ∃ d ∈ ds, d.effectiveBy t k = true := by
    exact ⟨fun ⟨_,d,m,e,_⟩ => ⟨d,m,e⟩,fun ⟨d,m,e⟩ => ⟨_,d,m,e,rfl⟩⟩
  rw [aux]
  clear aux
  induction ds with
  | nil => simp [cutoff]; omega
  | cons d ds ih =>
    have step : d.effectiveBy t k = true ↔ d.effectiveBy t day = true ∧ d.delivery.day.getD day ≤ k := by
      rw [effective,effective]
      cases d.delivery.day <;> simp
      exact ⟨fun ⟨u,v⟩ => ⟨⟨Nat.le_trans u h,v⟩,u⟩,fun ⟨⟨_,v⟩,u⟩ => ⟨u,v⟩⟩
    rw [cutoff]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,step]
    split
    · rename_i e
      have mn (x y : Nat) : min x y ≤ k ↔ x ≤ k ∨ y ≤ k := by omega
      simp only [e,true_and,mn,ih]
      simp [or_left_comm,or_assoc]
    · rename_i e
      simp [e,ih]

theorem populated : (∃ i, active t ds (cutoff t day ds) i) ↔ ∃ i, active t ds day i := by
  refine ⟨fun ⟨i,h⟩ => ⟨i,grows t ds (limit t ds day) i h⟩,?_⟩
  intro h
  rcases (before t ds day _ (limit t ds day)).mp (Nat.le_refl _) with e|m
  · rw [← e]
    exact h
  exact m

end Obligations.Audit.BookPriorityClaim
