import Envelope
namespace Ledger.Audit
set_option autoImplicit false
set_option maxHeartbeats 7200000

def scope260 : Area
  | [1,c,0,k,0,0,a,b,d] => 10 ≤ c ∧ c ≤ 40 ∧ c ≤ k ∧ a ≤ 1 ∧ b ≤ 1 ∧ d ≤ 2
  | v => regular axesP260 totalDomain v

theorem life260 {w : Nat} {cs : Row} (cert : Certified expanded260 axesP260 totalDomain w cs) :
    LivesOn expanded260 scope260 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded260,scope260]
  split
  · rename_i c k a b d
    split
    · rename_i bad
      simp at bad
      simp [admissible,halt]
      omega
    · rename_i good
      simp at good
      simp only [consolidation]
      split
      · rename_i dates
        simp at dates
        simp [admissible,halt]
        omega
      · rename_i dates
        simp at dates
        split
        · rename_i vis
          simp [visible,atMost] at vis
          simp [admissible,halt]
          omega
        · rename_i vis
          simp [visible,atMost] at vis
          exact iff_of_true rfl (by omega)
  · rename_i miss
    split
    · exact False.elim (miss _ _ _ _ _ rfl)
    · have e : expanded260 v = P260 v := by
        unfold expanded260
        split
        · exact False.elim (miss _ _ _ _ _ rfl)
        · rfl
      rw [← e]
      exact exact_frame cert judgeP260 v e

def scope259 : Area
  | [1,c,0,k,0,m,b,o,d] => m ≤ 2 ∧ Balance.Calendar ⟨c,0,k,0,m⟩ b o d 10 20
  | [1,c,0,k,0,m,b,o,d,n,a] => m ≤ 2 ∧ Balance.Calendar ⟨c,0,k,0,m⟩ b o d n a
  | v => regular axesP259 cessionDomain v

theorem active259 (c k m b o d n a : Nat) :
    admissible (if m > 2 then halt .outside else
      transferBook ⟨c,0,k,0,m⟩ b o d n a askP259) = true ↔
    m ≤ 2 ∧ Balance.Calendar ⟨c,0,k,0,m⟩ b o d n a := by
  split
  · simp [halt,admissible];omega
  · rw [Balance.chronology]
    exact ⟨fun h => ⟨by omega,h⟩,And.right⟩

theorem life259 {w : Nat} {cs : Row} (cert : Certified expanded259 axesP259 cessionDomain w cs) :
    LivesOn expanded259 scope259 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded259,scope259]
  split
  · exact active259 ..
  · exact active259 ..
  · rename_i miss1 miss2
    split
    · exact False.elim (miss1 _ _ _ _ _ _ rfl)
    · exact False.elim (miss2 _ _ _ _ _ _ _ _ rfl)
    · have e : expanded259 v = P259 v := by
        unfold expanded259
        split
        · exact False.elim (miss1 _ _ _ _ _ _ rfl)
        · exact False.elim (miss2 _ _ _ _ _ _ _ _ rfl)
        · rfl
      rw [← e]
      exact exact_frame cert judgeP259 v e

def portionFacts (k a b p d e g h i : Nat) :=
  5 ≤ k ∧ p ≤ 100 ∧ a ≤ 1 ∧ b ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧
    g ≤ 2 ∧ h ≤ 2 ∧ i ≤ 2

def scope168 : Area
  | [1,5,0,k,0,0,a,b,p,d,e] => portionFacts k a b p d e 0 0 0
  | [1,5,0,k,0,0,a,b,p,d,e,g,h,i] => portionFacts k a b p d e g h i
  | v => regular axesP168 totalDomain v

theorem active168 (k a b p d e g h i : Nat) :
    admissible (if k < 5 then halt .time else portionFile a b p d e g h i) = true ↔
    portionFacts k a b p d e g h i := by
  unfold portionFacts
  split
  · simp [admissible,halt];omega
  unfold portionFile
  split
  · rename_i bad
    simp at bad
    simp [admissible,halt]
    omega
  · rename_i good
    simp at good
    exact iff_of_true rfl (by omega)

theorem life168 {w : Nat} {cs : Row} (cert : Certified expanded168 axesP168 totalDomain w cs) :
    LivesOn expanded168 scope168 := by
  intro v
  rw [← existing]
  apply Iff.symm
  simp only [expanded168,scope168]
  split
  · exact active168 ..
  · exact active168 ..
  · rename_i miss1 miss2
    split
    · exact False.elim (miss1 _ _ _ _ _ _ rfl)
    · exact False.elim (miss2 _ _ _ _ _ _ _ _ _ rfl)
    · have e : expanded168 v = P168 v := by
        unfold expanded168
        split
        · exact False.elim (miss1 _ _ _ _ _ _ rfl)
        · exact False.elim (miss2 _ _ _ _ _ _ _ _ _ rfl)
        · rfl
      rw [← e]
      exact exact_frame cert judgeP168 v e

end Ledger.Audit
