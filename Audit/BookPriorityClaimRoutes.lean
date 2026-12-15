import Audit.BookPriorityClaimTime
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

variable (t : Terms n) (ds : List (Demand n)) (day : Nat)

theorem free_iff : direction t ds day = .free ↔ ¬ ∃ i, active t ds day i := by
  have r : (direction t ds day).represents (active t ds day) := direction_represents _ _ _
  cases h : direction t ds day <;> rw [h] at r
  · exact iff_of_true rfl (fun ⟨i,u⟩ => r i u)
  · rename_i i
    exact iff_of_false (by simp) (fun u => u ⟨i,(r i).mpr rfl⟩)
  obtain ⟨i,_,u,_⟩ := r
  exact iff_of_false (by simp) (fun v => v ⟨i,u⟩)

theorem one_iff (i : Fin n) : direction t ds day = .one i ↔
    active t ds day i ∧ ∀ j, active t ds day j → j = i := by
  have r : (direction t ds day).represents (active t ds day) := direction_represents _ _ _
  constructor
  · intro h
    rw [h] at r
    exact ⟨(r i).mpr rfl,fun j => (r j).mp⟩
  rintro ⟨u,v⟩
  cases h : direction t ds day <;> rw [h] at r
  · exact False.elim (r i u)
  · rw [(r i).mp u]
  obtain ⟨j,k,a,b,ne⟩ := r
  exact False.elim (ne ((v j a).trans (v k b).symm))

theorem competing_iff : direction t ds day = .competing ↔
    ∃ i j, active t ds day i ∧ active t ds day j ∧ i ≠ j := by
  have r : (direction t ds day).represents (active t ds day) := direction_represents _ _ _
  constructor
  · intro h
    rw [h] at r
    exact r
  rintro ⟨i,j,a,b,ne⟩
  cases h : direction t ds day <;> rw [h] at r
  · exact False.elim (r i a)
  · exact False.elim (ne (((r i).mp a).trans ((r j).mp b).symm))

theorem same_free : firstRoute t ds day = .free ↔ direction t ds day = .free := by
  rw [firstRoute,free_iff,free_iff,populated]

theorem keep_one (i : Fin n) (h : direction t ds day = .one i) :
    firstRoute t ds day = .one i := by
  obtain ⟨u,v⟩ := (one_iff _ _ _ _).mp h
  obtain ⟨j,hj⟩ := (populated t ds day).mpr ⟨i,u⟩
  have all := fun k hk => v k (grows t ds (limit t ds day) k hk)
  exact (one_iff _ _ _ _).mpr ⟨all j hj ▸ hj,all⟩

theorem divergence : firstRoute t ds day ≠ direction t ds day ↔
    ∃ i j, firstRoute t ds day = .one i ∧ active t ds day j ∧ j ≠ i := by
  constructor
  · intro ne
    have comp : direction t ds day = .competing := by
      cases h : direction t ds day with
      | free => exact False.elim (ne (((same_free _ _ _).mpr h).trans h.symm))
      | one i => exact False.elim (ne ((keep_one _ _ _ i h).trans h.symm))
      | competing => rfl
    cases e : firstRoute t ds day with
    | free => exact False.elim (ne (e.trans ((same_free _ _ _).mp e).symm))
    | competing => exact False.elim (ne (e.trans comp.symm))
    | one i =>
      obtain ⟨a,b,x,y,z⟩ := (competing_iff _ _ _).mp comp
      by_cases h : a = i
      · exact ⟨i,b,rfl,y,h ▸ Ne.symm z⟩
      exact ⟨i,a,rfl,x,h⟩
  rintro ⟨i,j,e,h,ne⟩ eq
  exact ne (((one_iff _ _ _ i).mp (eq.symm.trans e)).2 j h)

end Obligations.Audit.BookPriorityClaim
