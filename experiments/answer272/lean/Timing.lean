import Balance

/-! Сверка с независимыми запретами и уравнениями учёта.
Строгая и включительная границы основания, а также отдельный поздний
режим остаются значениями входа. Дни нумеруются без внутридневного спора. -/
namespace Ledger.Balance
open Narrow
set_option autoImplicit false
set_option maxHeartbeats 5000000

def Calendar (t : Time) (b o d n a : Nat) : Prop :=
  b ≤ o ∧ (d = 0 ∨ o ≤ d) ∧ 6 < n ∧ n ≤ a ∧ a ≤ t.cut ∧ t.cut ≤ t.seen

/-- Перечень самостоятельных препятствий. -/
def Bar (mode b o d n a : Nat) : Prop :=
  a < o ∨ n < b ∨ (mode = 0 ∧ b = n) ∨ (mode ≠ 2 ∧ n < o) ∨
    (d ≠ 0 ∧ (a < d ∨ (mode ≠ 2 ∧ n ≤ d)))

instance barDecision (mode b o d n a : Nat) : Decidable (Bar mode b o d n a) := by
  unfold Bar
  infer_instance

def Eligible (mode b o d n a : Nat) : Bool :=
  (before b n || (b == n && mode != 0)) &&
  (mode == 2 || (atMost o n && (off d || before d n))) &&
  atMost o a && (off d || atMost d a)

theorem by_bars (mode b o d n a : Nat) :
    Eligible mode b o d n a = true ↔ ¬Bar mode b o d n a := by
  simp [Eligible,Bar,off,before,atMost]
  omega

theorem chronology (t : Time) (b o d n a : Nat) :
    admissible (transferBook t b o d n a askP259) = true ↔ Calendar t b o d n a := by
  simp only [transferBook,Calendar]
  split
  · rename_i h
    simp [off,before,atMost] at h
    simp [halt,admissible]; omega
  · rename_i h
    simp [off,before,atMost] at h
    split
    · rename_i k
      simp [live,visible,atMost] at k
      simp [halt,admissible]; omega
    · rename_i k
      simp [live,visible,atMost] at k
      simp [openCase,admissible]; omega

theorem prepared (t : Time) (b o d n a : Nat) (hc : Calendar t b o d n a) :
    transferBook t b o d n a askP259 =
      openCase (settlement true true (decide (¬ Bar t.mode b o d n a)) 10 60 40
        (if o ≤ t.cut then 50 else 0)) askP259 := by
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := hc
  have bd : (off d || atMost o d) = true := by simp [off,atMost,p2]
  have permitted : Eligible t.mode b o d n a = decide (¬Bar t.mode b o d n a) := by
    cases h : Eligible t.mode b o d n a with
    | true => exact (decide_eq_true ((by_bars ..).mp h)).symm
    | false =>
      have bar : Bar t.mode b o d n a := by
        by_cases u : Bar t.mode b o d n a
        · exact u
        · rw [(by_bars ..).mpr u] at h; contradiction
      simp [bar]
  have v1 : atMost b o = true := decide_eq_true p1
  have v2 : before 6 n = true := decide_eq_true p3
  have v3 : atMost n a = true := decide_eq_true p4
  have v4 : live t a = true := decide_eq_true p5
  have v5 : visible t t.cut = true := decide_eq_true p6
  rw [← permitted]
  simp only [transferBook,v1,bd,v2,v3,v4,v5,Bool.and_self,Bool.not_true,
    Bool.or_self,Bool.false_eq_true,if_false]
  simp [Eligible,put,live,atMost]

theorem applied259 (t : Time) (b o d n a : Nat) (hc : Calendar t b o d n a)
    (s : Sheet) :
    accepts (transferBook t b o d n a askP259) s = true ↔
      ∀ r, r ∈ s ↔ Accounts true 10 60 (if Bar t.mode b o d n a then 0 else 40)
        (if o ≤ t.cut then 50 else 0) r := by
  rw [prepared _ _ _ _ _ _ hc]
  change valid _ _ = true ↔ _
  rw [accurate _ _ _ _ _ _ _ (by decide)]
  by_cases u : Bar t.mode b o d n a <;> simp [put,u]

theorem available_before_use (t : Time) (b o d n a : Nat) (hc : Calendar t b o d n a)
    (pass : ¬ Bar t.mode b o d n a) : o ≤ t.cut := by
  unfold Calendar at hc
  unfold Bar at pass
  omega

theorem remaining259 (t : Time) (b o d n a : Nat) (hc : Calendar t b o d n a) :
    byFacts (transferBook t b o d n a askP259) =
    readOne (if Bar t.mode b o d n a then 60 else 20) := by
  rw [prepared _ _ _ _ _ _ hc]
  by_cases u : Bar t.mode b o d n a
  · simp only [if_pos u,show decide (¬Bar t.mode b o d n a) = false by simp [u]]
    split <;> rfl
  · have avail := available_before_use _ _ _ _ _ _ hc u
    simp only [if_pos avail,if_neg u,decide_eq_true u];rfl

theorem extended259 (c k mode b o d n a : Nat) (sel : mode ≤ 2) :
    expanded259 [1,c,0,k,0,mode,b,o,d,n,a] =
    transferBook ⟨c,0,k,0,mode⟩ b o d n a askP259 := by
  simp [expanded259,show ¬mode > 2 by omega]

theorem x24_x26 :
    let early := expanded259 [1,20,0,20,0,2,9,21,0,10,20]
    let late := expanded259 [1,21,0,21,0,2,9,21,0,10,20]
    let withClaim := [[1,60,0,30,60,50,90,0,0]]
    answer early [[1,60,0,30,60,0,90,0,0]] = some (readOne 60) ∧
    accepts early withClaim = false ∧ answer late withClaim = some (readOne 60) :=
  ⟨rfl,rfl,rfl⟩

theorem notice_boundary :
    let g := fun m b o d => byFacts (expanded259 [1,20,0,20,0,m,b,o,d])
    g 0 9 10 0 = readOne 20 ∧ g 0 10 10 0 = readOne 60 ∧
    g 1 10 10 0 = readOne 20 ∧ g 1 10 11 0 = readOne 60 ∧
    g 0 9 9 10 = readOne 60 ∧ g 2 9 9 10 = readOne 20 ∧
    g 2 9 11 20 = readOne 20 ∧ g 2 9 11 21 = readOne 60 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ledger.Balance
