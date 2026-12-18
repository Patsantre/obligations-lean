import Envelope
namespace Ledger.Audit
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem tuple1 (xs : Row) (h : xs.length = 1) : ∃ z0, xs = [z0] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs
    · exact ⟨z0,rfl⟩
    · simp at h

theorem tuple2 (xs : Row) (h : xs.length = 2) : ∃ z0 z1, xs = [z0,z1] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs with
    | nil => simp at h
    | cons z1 xs =>
      cases xs
      · exact ⟨z0,z1,rfl⟩
      · simp at h

theorem tuple3 (xs : Row) (h : xs.length = 3) : ∃ z0 z1 z2, xs = [z0,z1,z2] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs with
    | nil => simp at h
    | cons z1 xs =>
      cases xs with
      | nil => simp at h
      | cons z2 xs =>
        cases xs
        · exact ⟨z0,z1,z2,rfl⟩
        · simp at h

theorem tuple4 (xs : Row) (h : xs.length = 4) : ∃ z0 z1 z2 z3, xs = [z0,z1,z2,z3] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs with
    | nil => simp at h
    | cons z1 xs =>
      cases xs with
      | nil => simp at h
      | cons z2 xs =>
        cases xs with
        | nil => simp at h
        | cons z3 xs =>
          cases xs
          · exact ⟨z0,z1,z2,z3,rfl⟩
          · simp at h

theorem tuple5 (xs : Row) (h : xs.length = 5) : ∃ z0 z1 z2 z3 z4, xs = [z0,z1,z2,z3,z4] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs with
    | nil => simp at h
    | cons z1 xs =>
      cases xs with
      | nil => simp at h
      | cons z2 xs =>
        cases xs with
        | nil => simp at h
        | cons z3 xs =>
          cases xs with
          | nil => simp at h
          | cons z4 xs =>
            cases xs
            · exact ⟨z0,z1,z2,z3,z4,rfl⟩
            · simp at h

theorem tuple6 (xs : Row) (h : xs.length = 6) : ∃ z0 z1 z2 z3 z4 z5, xs = [z0,z1,z2,z3,z4,z5] := by
  cases xs with
  | nil => simp at h
  | cons z0 xs =>
    cases xs with
    | nil => simp at h
    | cons z1 xs =>
      cases xs with
      | nil => simp at h
      | cons z2 xs =>
        cases xs with
        | nil => simp at h
        | cons z3 xs =>
          cases xs with
          | nil => simp at h
          | cons z4 xs =>
            cases xs with
            | nil => simp at h
            | cons z5 xs =>
              cases xs
              · exact ⟨z0,z1,z2,z3,z4,z5,rfl⟩
              · simp at h

/-- Из запаса имущества нельзя выплатить больше, чем осталось после
предыдущих расходов. Дни сетки 5 и 6 уже после дня 4. -/
theorem assets : ExtensionLaw axesP201 6 (fun _ => true) estateDomain judgeP201 := by
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨a,b,d,rfl⟩ := tuple3 xs (by simpa [axesP201] using sz)
  have h5 : c = 5 ∨ c = 6 := by
    have hc : [5,6].contains c = true :=
      (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).2 |>.1
    by_cases e : c = 5
    · exact Or.inl e
    by_cases d : c = 6
    · exact Or.inr d
    have e1 : (c == 5) = false := by simp [e]
    have e2 : (c == 6) = false := by simp [d]
    simp [List.contains,List.elem,e1,e2] at hc
  rcases h5 with rfl|rfl <;>
    simp [judgeP201,factsP201,put,live,atMost,estateDomain,before]
    <;> split <;> simp [openCase,admissible,halt] <;> omega

theorem terms144 : ExtensionLaw axesP144 6 (fun _ => true) totalDomain judgeP144 := by
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨a,b,rfl⟩ := tuple2 xs (by simpa [axesP144] using sz)
  exact iff_of_true rfl rfl

theorem terms159 : ExtensionLaw axesP159 7 (fun x => between 0 x 2) totalDomain judgeP159 := by
  intro c t k l m xs h
  have sz := range_length _ _ _ _ h
  obtain ⟨a,b,rfl⟩ := tuple2 xs (by simpa [axesP159] using sz)
  exact iff_of_true rfl rfl

def scope144 : Area
  | [1,c,0,42,0,0,_,s] => c ≤ 42 ∧ (s = 4 ∨ s = 5)
  | v => broad axesP144 6 (fun _ => true) totalDomain v

theorem life144 {w : Nat} {cs : Row} (cert : Certified expanded144 axesP144 totalDomain w cs) :
    LivesOn expanded144 scope144 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded144,scope144]
  split
  · split
    · rename_i h
      exact iff_of_true rfl (by simpa using h)
    · rename_i h
      exact iff_of_false (by decide) (by simpa using h)
  · rename_i miss
    split
    · exact False.elim (miss _ _ _ rfl)
    · have e : expanded144 v = P144 v := by
        unfold expanded144
        split
        · exact False.elim (miss _ _ _ rfl)
        · rfl
      rw [← e]
      exact interval_frame cert _ _ _ terms144 v e

def scope159 : Area
  | [1,c,0,5,0,0,e,p] =>
    3 ≤ c ∧ c ≤ 5 ∧ 5 ≤ e ∧ e ≤ 6 ∧ (c < 5 ∨ p + (if e = 5 then 8 else 0) ≤ 10)
  | v => broad axesP159 7 (fun x => between 0 x 2) totalDomain v

theorem life159 {w : Nat} {cs : Row} (cert : Certified expanded159 axesP159 totalDomain w cs) :
    LivesOn expanded159 scope159 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded159,scope159]
  split
  · rename_i c e p
    by_cases h : e = 5 <;> simp [between,put,h]
      <;> split
      <;> first | (simp [halt,admissible]; omega)
                | (split <;> first | (simp [halt,admissible]; omega) | exact iff_of_true rfl (by omega))
  · rename_i miss
    split
    · exact False.elim (miss _ _ _ rfl)
    · have e : expanded159 v = P159 v := by
        unfold expanded159
        split
        · exact False.elim (miss _ _ _ rfl)
        · rfl
      rw [← e]
      exact interval_frame cert _ _ _ terms159 v e

def scope219 : Area
  | [1,4,0,4,0,0,a,t,d,p] => a ≤ 1 ∧ t ≤ 2 ∧ Interest.Complete a t d p
  | v => regular axesP219 totalDomain v

theorem life219 {w : Nat} {cs : Row} (cert : Certified expanded219 axesP219 totalDomain w cs) :
    LivesOn expanded219 scope219 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded219,scope219]
  split
  · rename_i a t d p
    split
    · rename_i bad
      simp at bad
      simp [admissible,halt]
      omega
    · rename_i good
      simp at good
      change admissible (factsP219 ⟨4,0,4,0,0⟩ a t d p askP219) = true ↔ _
      rw [Interest.precision _ _ _ _ _ (by omega)]
      exact ⟨fun h => ⟨by omega,by omega,h⟩, fun h => h.2.2⟩
  · rename_i miss
    split
    · exact False.elim (miss _ _ _ _ rfl)
    · have e : expanded219 v = P219 v := by
        unfold expanded219
        split
        · exact False.elim (miss _ _ _ _ rfl)
        · rfl
      rw [← e]
      exact exact_frame cert judgeP219 v e

end Ledger.Audit
